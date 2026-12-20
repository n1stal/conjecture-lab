# SPDX-License-Identifier: GPL-3.0-only
# All generated sources and executable outputs stay in this directory.
.DEFAULT_GOAL := test
.NOTPARALLEL:
.DELETE_ON_ERROR:
export LC_ALL := C
export OMP_NUM_THREADS := 1
export OPENBLAS_NUM_THREADS := 1
export MKL_NUM_THREADS := 1
export TMPDIR := $(CURDIR)/build
UPSTREAM ?= ../assets/upstream
INPUT ?= $(UPSTREAM)/weights-poc8m_w2048_tf2t3_pruned_v5k_np2.c5
CALIBRATION ?= calibration.bin
CXX ?= g++
COMMON = -std=c++17 -march=x86-64-v3 -ffp-contract=off -fno-fast-math -I$(UPSTREAM)/src/tf1 -I.
FLAGS = $(COMMON) -O3 -DWC_FAST

HEADERS = $(filter-out runtime.h data.h,$(wildcard *.h))
REF = $(UPSTREAM)/src/tf1/weights_io_compressed.cpp
BRIDGE = baseline pack rebuild direct
STAMP = $$(cat build/stamp.txt)
TIME = /usr/bin/time -f '%e %U %S %M' -o $@.time
PY = python3 -B

.PHONY: test check unit extract train fit-order
build results:
	mkdir -p $@

check:
	echo "06e64067bbbf113f0c4b547074ed54b9373f228bb62f6a73b603cbeac83a5508  $(INPUT)" | sha256sum -c -
	echo "54e560fc88e8274278bf7299189f65b782c03ef0ff844e7ae5c4692350f9bb4a  $(REF)" | sha256sum -c -
	echo "f28c6f5ea6ab9f5cc0e583e46b032cbf0900f1db2c9a171e8b5b35bd766c798f  $(UPSTREAM)/src/tf1/weights_io.h" | sha256sum -c -
	echo "2d17719e0ec5e4dbb8bd52d00a7c87cc94256dabb114e3ae7ea3eed13d75a859  $(UPSTREAM)/src/meld.h" | sha256sum -c -
	echo "e7fb30190174d7961df924b274695e055cb17a1f4f891826b675d6c3ce033e25  $(UPSTREAM)/train/repack_bfsga002.py" | sha256sum -c -

$(addprefix build/,$(addsuffix .cpp,$(BRIDGE))): build/%.cpp: bridge.py $(REF) | build
	$(PY) $< $* $(UPSTREAM)

build/net.bin: $(CALIBRATION) | build
	test "$$(wc -c <$<)" = 776
	cp $< $@

build/orders.bin: row-order.bin | build
	test "$$(wc -c <$<)" = 266
	cp $< $@

build/pack: build/pack.cpp $(HEADERS) Makefile
	$(CXX) $(FLAGS) $< -o $@

build/model.wc: build/pack $(INPUT) build/net.bin build/orders.bin | check
	$(TIME) ./build/pack $(INPUT) >$@ 2>build/encoder.log

build/stamp.txt: build/model.wc stamp.py
	$(PY) stamp.py $< > $@

build/baseline: build/baseline.cpp Makefile
	$(CXX) $(FLAGS) $< -o $@

build/direct build/rebuild: build/%: build/%.cpp $(HEADERS) build/stamp.txt Makefile
	$(CXX) $(FLAGS) -DWC_FNV=$(STAMP) $< -o $@

build/base.raw: build/baseline $(INPUT) | check
	$(TIME) ./build/baseline $(INPUT) >$@

build/new.raw: build/direct build/model.wc
	$(TIME) ./build/direct build/model.wc >$@

build/restored.c5: build/rebuild build/model.wc
	$(TIME) ./build/rebuild build/model.wc >$@

build/checks: checks.cpp $(HEADERS) | build
	$(CXX) $(FLAGS) $< -o $@

unit: build/checks build/net.bin | results
	./build/checks >results/unit.txt
	cat results/unit.txt

test: check unit build/base.raw build/new.raw build/restored.c5
	cmp $(INPUT) build/restored.c5
	cmp build/base.raw build/new.raw
	printf '%s  %s\n' 3008727a534a45d8899a2adef0c43acd3eed93ff3dfb8d80dc9d14c22cac4a84 build/model.wc | sha256sum -c -
	printf '%s  %s\n' 63bc252112f59d6c12c6c8d79d72a9f9c3ea979db314a843234785d2d88ecd73 build/new.raw | sha256sum -c -

# Research diagnostics. The reference loader is compiled locally from the pinned source.
extract: build/tensors.bin build/tensors.txt build/np2.bin
build/extract.cpp: prepare.py $(REF) | build
	$(PY) $< $(UPSTREAM)
build/extract: build/extract.cpp
	$(CXX) $(FLAGS) $< -o $@
build/tensors.bin build/tensors.txt build/np2.bin &: build/extract $(INPUT) | check
	./build/extract $(INPUT) >build/tensors.bin 2>build/tensors.txt

# Optional regeneration of the 776-byte residual model (charged inside every file).
build/collect: bench.cpp data.h $(HEADERS) | build
	$(CXX) $(FLAGS) -DWC_COLLECT $< -o $@
build/points.bin: build/collect build/tensors.bin build/tensors.txt build/net.bin build/orders.bin
	./build/collect $(INPUT) 2>build/collect.log
build/train: train.cpp calibrate.h code.h range.h Makefile | build
	$(CXX) -O3 -march=x86-64-v3 -ffast-math -std=c++17 -Wall -Wextra $< -o $@
build/trained.bin: build/train build/points.bin
	$(TIME) ./build/train 28 4096 $@ >build/training.log
train: build/trained.bin
	sha256sum build/points.bin $(CALIBRATION) build/trained.bin
	cmp $(CALIBRATION) build/trained.bin

# Refit the 266 choices by screening the four reversible row traversals.
build/orderbench: bench.cpp data.h $(HEADERS) Makefile | build
	$(CXX) $(FLAGS) -DWC_ORDER_FIT $< -o $@
build/order-%.log: build/orderbench build/tensors.bin build/tensors.txt build/net.bin build/orders.bin
	ROW_ORDER=$* ./build/orderbench $(INPUT) 2>$@
build/fitted-orders.bin: orderfit.py build/order-0.log build/order-1.log build/order-2.log build/order-3.log
	$(PY) $^ $@
fit-order: build/fitted-orders.bin
	cmp row-order.bin $<
