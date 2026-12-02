typedef unsigned long size_t; typedef long ssize_t;
ssize_t read(int, void *, size_t); ssize_t write(int, const void *, size_t);
static unsigned char buf[4096]; static unsigned hist[1024];
unsigned mix(unsigned x) { x ^= x >> 16; x *= 0x45d9f3b; x ^= x >> 16; return x; }
int main(void) {
  ssize_t n; unsigned acc = 0;
  while ((n = read(0, buf, sizeof buf)) > 0) {
    for (ssize_t i = 0; i < n; i++) { hist[buf[i]]++; acc = mix(acc + buf[i]); }
    for (int k = 0; k < 4; k++) write(1, &acc, 4);       /* small writes in a loop */
  }
  return (int)acc;
}
