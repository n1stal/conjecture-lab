# Reproduce Brainfreeze's build packages in a disposable Ubuntu filesystem.
FROM ubuntu:noble-20260917@sha256:534baea6a22c03a63003dbc8dbe78fe34bc0d7e595d9a9dc9834884ff530eb55
ENV DEBIAN_FRONTEND=noninteractive
COPY mozilla.crt /etc/ssl/certs/ca-certificates.crt
COPY install.sh /opt/brainfreeze-install.sh
RUN apt-get update --snapshot 20260927T160000Z --error-on=any \
 && apt-get install -y --no-install-recommends --snapshot 20260927T160000Z \
    build-essential make binutils ca-certificates curl gnupg gawk python3 \
    clang-18 lld-18 llvm-18 libclang-rt-18-dev time \
 && bash /opt/brainfreeze-install.sh > /opt/versions.log 2>&1 \
 && grep 'all .*build-relevant packages have the versions' /opt/versions.log \
 && rm -rf /var/lib/apt/lists/*
WORKDIR /work
