FROM debian:trixie-slim
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update -o Acquire::Retries=3 --error-on=any && apt-get install -y --no-install-recommends \
  texlive-latex-extra texlive-xetex lmodern fonts-lmodern \
  && pdflatex --version && xelatex --version && synctex --help >/dev/null \
  && rm -rf /var/lib/apt/lists/*
WORKDIR /work
RUN apt-get update -o Acquire::Retries=3 --error-on=any && apt-get install -y --no-install-recommends texlive-fonts-recommended \
  && kpsewhich pzdr.tfm && rm -rf /var/lib/apt/lists/*
COPY compile.sh /usr/local/bin/compile-manuscripts
ENTRYPOINT ["bash", "/usr/local/bin/compile-manuscripts"]
