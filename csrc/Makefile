# Fast readers for large binary LRAT proofs (optional: the Python reader is used when they are missing).
# `make` builds them into ../tools/bin, where proof-compiler looks for its tools.
CC ?= cc
CFLAGS ?= -O2 -Wall
BIN ?= ../tools/bin

all: $(BIN)/lratstat $(BIN)/lratcore

$(BIN)/%: %.c
	mkdir -p $(BIN)
	$(CC) $(CFLAGS) -o $@ $<

clean:
	rm -f $(BIN)/lratstat $(BIN)/lratcore

.PHONY: all clean
