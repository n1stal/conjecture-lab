// First Light — deterministic acoustic models. Bows and hammers have no sample inputs.
// This small synthesis kernel is called from score.py. Stereo arrays are interleaved.
#include <algorithm>
#include <array>
#include <cmath>
#include <random>

constexpr double TAU = 6.2831853071795864769, SR = 48000.;
struct Dice {
    std::mt19937 gen;
    explicit Dice(unsigned s) : gen(s) {}
    double u() { return gen() / 4294967296.; }
    double signedU() { return 2 * u() - 1; }
};
double ease(double t) {
    t = std::clamp(t, 0., 1.);
    return t * t * (3 - 2 * t);
}
double bell(double x, double peak, double width) {
    double d = (x - peak) / width;
    return std::exp(-.5 * d * d);
}
double cents(double c) { return std::exp2(c / 1200.); }

// A key always excites the same imperfectly tuned unison. The hammer position,
// contact time and force vary. Each mode has a prompt and a coupled polarization.
extern "C" void felt(float *out, int length, int key, double force, unsigned seed) {
    Dice piano(7829 + key * 73), hit(seed);
    const double pitch = (key - 60) / 30.;
    const double f =
        440 * std::exp2((key - 69) / 12.) *
        cents(2.4 * pitch * pitch * pitch + 0.9 * piano.signedU() + .16 * hit.signedU());
    const int count = (key < 32 ? 1 : (key < 45 ? 2 : 3));
    const double stiffness = (0.000142 + 0.000097 * std::pow((key - 47) / 17., 2) +
                              .00024 * std::pow(std::max(key - 64, 0) / 20., 2)) *
                             (1 + .14 * piano.signedU());
    const double strike = .124 + .014 * piano.signedU() - .017 * pitch + .002 * hit.signedU();
    const double cutoff = (712 + 1000 * force + f * .41) * (1 + .065 * hit.signedU());
    const double t1 = (1.963 * std::pow(210. / f, .402)) * (1 + .07 * piano.signedU());
    double unison = .99 - .40 * ease((f - 218.) / 682.);
    double tune[3] = {0., (.63 + piano.u() * 1.10) * unison, -(.72 + piano.u() * 1.06) * unison};
    const double balance[3] = {count == 1   ? 1.
                               : count == 2 ? .59
                                            : .49,
                               count == 2 ? .41 : .29, .22};
    if (count == 2) {
        tune[1] -= .18;
        tune[0] -= .61;
    }
    const double widths[3] = {0., -.19, .20};
    const int H = std::min(62, int(9500 / f));
    const double body = (.75 + .25 * ease((f - 60) / 190));
    for (int h = 1; h <= H; ++h) {
        const double hz = h * f * std::sqrt((1 + stiffness * h * h) / (1 + stiffness));
        if (hz > 9500.)
            break;
        double a = std::sin(TAU * .5 * h * strike) / std::sin(TAU * .5 * strike) /
                   std::pow(h, 1.377 + .34 * ease((f - 83) / 225) - .142 * force);
        // Wool takes out the top of the spectrum. Bridge transmission is uneven.
        a *= 1 / std::sqrt(1. + std::pow(hz / cutoff, 4.2));
        a *= .52 + .48 * ease((hz - 38) / 153);
        a *= .93 + .14 * bell(hz, 203, 47) + .10 * bell(hz, 552, 74) - .19 * bell(hz, 918, 92);
        a *= std::exp(.19 * piano.signedU() + .048 * hit.signedU());
        a *= body;
        // The soft pedal favours the speaking length's lowest mode.
        a *= 1. - (.259 - .18 * force) * ease((h - 1.) / .94) * ease((f - 142) / 167);
        a *= 1. - .093 * ease((h - 2.) / 2.);
        // Front end decay has a pitch- and partial-dependent transfer to the board.
        const double tau = t1 * std::pow(h, -.38) * (1 + .115 * piano.signedU());
        const double prompt = tau * (.214 + .066 * piano.signedU());
        const double tail = .517 + .073 * piano.signedU() - .064 * ease((hz - 660) / 3000);
        const double phase =
            (.86 + 1.46 * ease(h / 3.)) * piano.signedU() + .15 * hit.signedU() + .2;
        const double spread = .17 * piano.signedU() * ease(hz / 670.);
        const double att = (.00554 + .00596 / (.43 + f / 285.) + .00216 * hit.u()) *
                           (1.19 - .38 * force) / (1. + .080 * (h - 1));
        for (int s = 0; s < count; ++s) {
            const double freq = hz * cents(tune[s] + (.10 + .018 * h) * piano.signedU());
            const double p = phase + .15 * piano.signedU();
            const double pan = spread + widths[s] + .036 * piano.signedU();
            const double L = a * balance[s] * (1. - pan), R = a * balance[s] * (1. + pan);
            // Recursive complex sinusoid. Tiny separation of polarizations makes
            // an after-ring even on the single wound bass strings.
            const double wf = TAU / SR * freq;
            const double ws = wf * cents(-.57 + .39 * piano.signedU());
            // Retain a little extra energy in the offset mode of each string.
            const double df = std::exp(-1. / (SR * prompt)), ds = std::exp(-1. / (SR * tau));
            const double fx = df * std::cos(wf), fy = df * std::sin(wf);
            const double sx = ds * std::cos(ws), sy = ds * std::sin(ws);
            double x = (1. - tail) * std::cos(p), y = (1. - tail) * std::sin(p);
            double z = tail * std::cos(p + .24), w = tail * std::sin(p + .24);
            int n = std::min(length, int(tau * 8.6 * SR));
            const int rise = std::min(n, int(att * SR));
            for (int i = 0; i < n; ++i) {
                const double val = (y + w) * (i < rise ? ease(double(i) / rise) : 1.);
                out[2 * i] += float(L * val);
                out[2 * i + 1] += float(R * val);
                const double oldX = x, oldZ = z;
                x = x * fx - y * fy;
                y = y * fx + oldX * fy;
                z = z * sx - w * sy;
                w = w * sx + oldZ * sy;
            }
        }
    }
}

// Stochastic continuous control. The time constants for vibrato, bow movements,
// finger pressure, and broadband grain are deliberately different on each desk.
struct Noise {
    double t = 1., a = 0, b = 0;
    double step(Dice &rng, double dt) {
        if (t >= 1.) {
            t -= 1.;
            a = b;
            b = rng.signedU();
        }
        double v = a + (b - a) * ease(t);
        t += dt;
        return v;
    }
};

// The spectrum of a bowed string is shaped by the air mode, broad wood
// resonances, and the bridge. Four different body sizes share this curve.
double wood(double hz, int section, double size) {
    const double fund[] = {65., 104., 205., 278.};
    const double p = hz / (fund[section] * size);
    const double base = .31 + .23 * ease(p / 1.5);
    const double body = base + .45 * bell(p, 1., .165) + .48 * bell(p, 1.62, .20) +
                        .40 * bell(p, 2.13, .185) + .30 * bell(p, 2.90, .375) +
                        .24 * bell(p, 3.8, .29) + .17 * bell(p, 5.25, .78);
    const double bridge = 1. + .65 * bell(hz, 1650 + section * 276, 390. + section * 40);
    return body * bridge;
}

// Each call is ONE player. No chorus effect, pitch-bent samples or time-stretch.
// Section 0 bass, 1 cello, 2 viola, 3 violin. Controls sampled every millisecond.
extern "C" void bowed(float *out, int n, int section, double f, double intensity, double tuning,
                      double scoop, double character, unsigned seed, unsigned instrument,
                      const float *energy) {
    Dice player(instrument), play(seed);
    constexpr int stride = 48;
    const int H = std::min(65, int(7800. / f));
    const double bodySize = 1 + .073 * player.signedU();
    const double slope = .876 + player.signedU() * .102 + .081 * (3 - section) / 3.;
    const double edge = 1 + .11 * player.signedU();
    const double bright = 1040. + 320 * section;
    const double baseVib = 3.92 + .40 * section + .47 * player.signedU() + .32 * play.signedU();
    double depth =
        (4.3 + 2.48 * section + 3.3 * intensity) * (1. + .225 * player.signedU()) * character;
    double vibPhase = play.u() * TAU;
    double phase = play.u() * TAU;
    const double pos = .09 + .028 * player.signedU() + .009 * play.signedU();
    const double amp = 1 + .09 * player.signedU();
    const double catchTime = .059 + .063 * play.u();
    Noise drift, vRate, vDepth, slowArm, hand, grain, bowPos;
    struct Mode {
        double g = 0, phi = 0, hx = 0, hy = 0, dx = 0, dy = 0, color = 0;
        Noise texture;
    };
    std::array<Mode, 66> modes{};
    for (int h = 1; h <= H; ++h) {
        auto &m = modes[h];
        const double hz = f * h;
        m.g = wood(hz, section, bodySize) * std::pow(h, -slope) * amp *
              std::exp(.30 * player.signedU() + .077 * play.signedU());
        // A body impulse has a different phase response at each harmonic.
        m.phi = player.signedU() * 2.13;
        m.color = play.u() * TAU;
    }
    double previous = TAU * f / SR;
    for (int j = 0; j < n; j += stride) {
        double t = j / SR;
        const int steps = std::min(n - j, stride);
        double gesture = std::clamp(double(energy[j]), 0., 1.4);
        double pressure = intensity * (.63 + .37 * gesture);
        vibPhase += TAU * .001 * (baseVib + .45 * vRate.step(play, .0036) + .16 * gesture);
        double vibrato = depth * (.84 + .16 * gesture + .24 * vDepth.step(play, .0048)) *
                         (.34 + .66 * ease(t / .33)) *
                         (std::sin(vibPhase) + .055 * std::sin(2 * vibPhase));
        double detune = tuning + vibrato + 4.9 * drift.step(play, .00236) +
                        1.2 * hand.step(play, .022) + scoop * (1. - ease(t / catchTime));
        double delta = TAU * f * cents(detune) / SR;
        double step = (delta - previous) / steps;
        double arm = slowArm.step(play, .00395);
        double rough = grain.step(play, .053);
        double flow = 1. + .088 * arm + .024 * rough;
        double bow = pos + .012 * bowPos.step(play, .0028);
        double cutoff = (bright + 1650. * pressure + 195 * arm) * edge;
        for (int h = 1; h <= H; ++h) {
            Mode &m = modes[h];
            double hz = f * h;
            // Tilt and roughness grow with bow pressure and harmonic order.
            double damping = 1. / std::sqrt(1. + std::pow(hz / cutoff, 4.));
            double texture = m.texture.step(play, .013 + .006 * h);
            double thin = std::min(h / 11., 1.);
            double notch = .825 + .175 * std::cos(TAU * h * bow);
            double level = m.g * damping * flow * notch *
                           (1. + (.071 + .277 * thin) * texture + .052 * thin * rough);
            // Moving formant response causes a slight shimmer even in unison.
            double phi = m.phi + (.038 + .264 * thin) * texture + .13 * thin * arm +
                         .07 * std::sin(vibPhase + m.color) * std::min(hz / 1000., 1.);
            double ax = level * std::cos(phi), ay = level * std::sin(phi);
            m.dx = (ax - m.hx) / steps;
            m.dy = (ay - m.hy) / steps;
        }
        // Recurrence builds all harmonics from the instantaneous fundamental.
        for (int k = 0; k < steps; ++k) {
            double x = std::cos(phase), y = std::sin(phase), a = x, b = y, v = 0.;
            for (int h = 1; h <= H; ++h) {
                Mode &m = modes[h];
                m.hx += m.dx;
                m.hy += m.dy;
                v += m.hx * b + m.hy * a;
                double next = a * x - b * y;
                b = a * y + b * x;
                a = next;
            }
            out[j + k] = float(v * energy[j + k]);
            previous += step;
            phase += previous;
            if (phase > TAU)
                phase -= TAU;
        }
    }
}
