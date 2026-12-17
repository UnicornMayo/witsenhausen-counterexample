import LongFast

namespace LongGrid
open Packed
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

private theorem step (a k b : Nat) (hb : a+k = b)
    (ha : scan fastRow a = true) (hk : fastChunk a k = true) :
    scan fastRow b = true := by
  rw [← hb]; exact fastExtend ha hk

private theorem block0 : fastChunk 0 32 = true := by decide +kernel
private theorem rows32 : scan fastRow 32 = true :=
  step 0 32 32 rfl (by rfl) block0

private theorem block32 : fastChunk 32 32 = true := by decide +kernel
private theorem rows64 : scan fastRow 64 = true :=
  step 32 32 64 rfl rows32 block32

private theorem block64 : fastChunk 64 32 = true := by decide +kernel
private theorem rows96 : scan fastRow 96 = true :=
  step 64 32 96 rfl rows64 block64

private theorem block96 : fastChunk 96 32 = true := by decide +kernel
private theorem rows128 : scan fastRow 128 = true :=
  step 96 32 128 rfl rows96 block96

private theorem block128 : fastChunk 128 32 = true := by decide +kernel
private theorem rows160 : scan fastRow 160 = true :=
  step 128 32 160 rfl rows128 block128

private theorem block160 : fastChunk 160 32 = true := by decide +kernel
private theorem rows192 : scan fastRow 192 = true :=
  step 160 32 192 rfl rows160 block160

private theorem block192 : fastChunk 192 32 = true := by decide +kernel
private theorem rows224 : scan fastRow 224 = true :=
  step 192 32 224 rfl rows192 block192

private theorem block224 : fastChunk 224 32 = true := by decide +kernel
private theorem rows256 : scan fastRow 256 = true :=
  step 224 32 256 rfl rows224 block224

private theorem block256 : fastChunk 256 32 = true := by decide +kernel
private theorem rows288 : scan fastRow 288 = true :=
  step 256 32 288 rfl rows256 block256

private theorem block288 : fastChunk 288 32 = true := by decide +kernel
private theorem rows320 : scan fastRow 320 = true :=
  step 288 32 320 rfl rows288 block288

private theorem block320 : fastChunk 320 32 = true := by decide +kernel
private theorem rows352 : scan fastRow 352 = true :=
  step 320 32 352 rfl rows320 block320

private theorem block352 : fastChunk 352 32 = true := by decide +kernel
private theorem rows384 : scan fastRow 384 = true :=
  step 352 32 384 rfl rows352 block352

private theorem block384 : fastChunk 384 32 = true := by decide +kernel
private theorem rows416 : scan fastRow 416 = true :=
  step 384 32 416 rfl rows384 block384

private theorem block416 : fastChunk 416 32 = true := by decide +kernel
private theorem rows448 : scan fastRow 448 = true :=
  step 416 32 448 rfl rows416 block416

private theorem block448 : fastChunk 448 32 = true := by decide +kernel
private theorem rows480 : scan fastRow 480 = true :=
  step 448 32 480 rfl rows448 block448

private theorem block480 : fastChunk 480 32 = true := by decide +kernel
private theorem rows512 : scan fastRow 512 = true :=
  step 480 32 512 rfl rows480 block480

private theorem block512 : fastChunk 512 32 = true := by decide +kernel
private theorem rows544 : scan fastRow 544 = true :=
  step 512 32 544 rfl rows512 block512

private theorem block544 : fastChunk 544 32 = true := by decide +kernel
private theorem rows576 : scan fastRow 576 = true :=
  step 544 32 576 rfl rows544 block544

private theorem block576 : fastChunk 576 32 = true := by decide +kernel
private theorem rows608 : scan fastRow 608 = true :=
  step 576 32 608 rfl rows576 block576

private theorem block608 : fastChunk 608 32 = true := by decide +kernel
private theorem rows640 : scan fastRow 640 = true :=
  step 608 32 640 rfl rows608 block608

private theorem block640 : fastChunk 640 32 = true := by decide +kernel
private theorem rows672 : scan fastRow 672 = true :=
  step 640 32 672 rfl rows640 block640

private theorem block672 : fastChunk 672 32 = true := by decide +kernel
private theorem rows704 : scan fastRow 704 = true :=
  step 672 32 704 rfl rows672 block672

private theorem block704 : fastChunk 704 32 = true := by decide +kernel
private theorem rows736 : scan fastRow 736 = true :=
  step 704 32 736 rfl rows704 block704

private theorem block736 : fastChunk 736 25 = true := by decide +kernel
private theorem rows761 : scan fastRow 761 = true :=
  step 736 25 761 rfl rows736 block736

theorem checked : check Packed.endV Packed.rhs = true := correct rows761
#print axioms checked
end LongGrid

