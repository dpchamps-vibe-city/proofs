# Use the same Ubuntu base as the original runner, with a dated package archive.
FROM buildpack-deps:noble-scm@sha256:f90faa09501dad2504f1a69fb3b124bb4efcf73d37d24fe812817004ec761c5c

ARG UBUNTU_SNAPSHOT=20261212T000000Z
RUN set -eux; \
    printf 'Types: deb\nURIs: https://snapshot.ubuntu.com/ubuntu/%s/\nSuites: noble noble-updates noble-security\nComponents: main universe\nSigned-By: /usr/share/keyrings/ubuntu-archive-keyring.gpg\nCheck-Valid-Until: no\n' "$UBUNTU_SNAPSHOT" > /etc/apt/sources.list.d/ubuntu.sources; \
    apt-get -o Acquire::Retries=2 update --error-on=any; \
    DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
        build-essential clang fd-find gfortran pkg-config ripgrep \
        libgmp-dev liblapack-dev libmpfr-dev libopenblas-dev \
        python3-dev python3-gmpy2 python3-mpmath python3-numpy python3-pip python3-scipy python3-sympy; \
    ln -s /usr/bin/fdfind /usr/local/bin/fd; \
    rm -rf /var/lib/apt/lists/*

# Ubuntu Noble has no python-flint package. Install the pinned CPython 3.12 wheel.
COPY requirements-numerics.txt /tmp/requirements-numerics.txt
RUN python3 -m pip install --index-url https://pypi.org/simple --no-cache-dir \
    --only-binary=:all: --no-deps --require-hashes --target /usr/local/lib/python3.12/dist-packages \
    -r /tmp/requirements-numerics.txt
