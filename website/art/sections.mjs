// The four sampling heights used in the model of |z¹⁰ − 1|.
// Spacing near level one is deliberately nonlinear, so the narrow tips
// can be distinguished. Geometry and the numerical readout use this same map.
export const depths = [.16, .41, .69, 1]
export const levelAt = depth => 1 - (1 - .771 * depth) ** 7.35

export function inspectionFrame(shape, choice, miss = -1, phase = .66) {
  const parameter = shape === 3 ? depths[choice - 1] ?? 0 : shape === 1 ? miss : 0
  return { progress: shape / 3, study: [shape, choice, parameter, phase], scale: .94 }
}

export function printPath(shape, choice = 0) {
  return '/images/artwork-' + shape + (choice ? '-' + choice : '') + '.webp'
}
