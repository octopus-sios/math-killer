import Conjectures.DysonSix.Evaluate

/-!
Symmetry checks on the lookup table. The first six permutations
transpose a pair of root vertices, the seventh transposes the tail,
and the last is the identity. The table for the self-complementary
root orbit also checks the action on the label indices.
-/

namespace DysonSix.Raw
open Search

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 8192

noncomputable def action (k : Nat) := get 0xedcba9876543210e9876dcba543210ecdba8976521430ebcda7896240513edbca9786453201eacbd6879103254edabc9678345012edcab9867534120 60 k

noncomputable def move (a d : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => Nat.add (Nat.shiftLeft (get a 1 (get d 4 i)) i) (move a d i)

noncomputable def swapBlock (r : Nat) := Nat.beq (get 0x6122814486000 1 r) 1
noncomputable def partner (u : Nat) := get (Nat.add (Nat.add (Nat.add 0xa0280a0280a0280a028096680a028096280a0280a0280a0280a0280a0280a02809da80a0280a0274a0280a0280a02809d673a0280a0280a0280a0280a0280a0280a0280a02809fa80a02809f680a0280a0280a0280a0280a0280a027fa0280a0280a0000 (Nat.shiftLeft 0xa0280a0280a02809a280a028099e64a0280a0280a0280a0280a0280a0280a0280a02809f280a0280a027aa0280a0280a027b9e680a0280a0280a0280a0280a0280a0280a0280a0278a0280a0277a0280a0280a0280a0280a0280a02808fa80a0280a0280 800)) (Nat.shiftLeft (Nat.add 0x94a80a028094e80a0250a0280a028094680a0280a0280a0280a0280a0280a0280a0280a0280a0280a0271a0280a02809be809ca80a02809b680a0270a0280a02809ba80a0280a0280a0280a0280a0280a0280a0280a0280a02809a680a0280a0266a0265 (Nat.shiftLeft 0x97680a0280a025ba0280a0280a02809725aa0280a0280a0280a0280a0280a0280a0280a02808f680a02808f280a0280a0280a0280a0280a0280a0280a028095a80a028095e80a0280a0280a0280a0280a0280a0280a0280a0280a0254a0280a028095680 800)) 1600)) (Nat.shiftLeft (Nat.add (Nat.add 0xa0280a0280a0249a028091a80a028091680a0280a0280a0248a0280a024791280a0280a0280a0280a0280a0280a0280a0280a0280a0280a028098a80a028098e8098280a028098680a025ea0280a028097e80a0280a0280a0280a0280a0280a0280a0280 (Nat.shiftLeft 0xa0239a0280a0280a02808ea38a0280a0280a0280a0280a0280a0280a0280a0280a028093680a0280a024fa024ba0280a0280a028093a80a028092a4ca0280a0280a0280a0280a0280a0280a0280a026ba0280a026c9aa80a0280a0280a0280a0280a0280 800)) (Nat.shiftLeft (Nat.add 0xa0280a0280a0280a0280a0280a02808de80a02808da80a0280a0280a0280a0280a0280a0280a0280a028090a80a0280a0280a024390680a0280a0280a0280a0280a0280a0280a028090280a02808fe80a0280a0280a0280a0280a0280a02808ee80a0280 (Nat.shiftLeft 0x181704c831e07e1dc66188350a4300a0c7338c0324bb30d9c6819b29c99254a2280945756155d5b53d544fd334e93211c434250d3c4f63acef38ce86f9b570db06f1b16297c5e18760d7781a0d815f57c4554851d78dd7779d688e1f8c680a02808d680 800)) 1600)) 3200)) 10 u

noncomputable def testID (a : Nat) :=
  let u := idx a
  Nat.blt u 640 &&
    Nat.beq (idx (Nat.sub 32767 a))
      (bif swapBlock (Nat.mod a 64) then partner u else u) &&
    allN (fun k => Nat.beq (idx (move a (action k) 15)) u) 8

noncomputable def validIndex (i : Nat) : Nat → Bool
 | 0 => true
 | n+1 => testID i && validIndex (i+1) n

noncomputable def Indices (i : Nat) := ∀ j, i ≤ j → j < 32768 → testID j = true

private theorem combineIDs {i n : Nat} (h : validIndex i n = true) (next : Indices (i+n)) :
    Indices i := by
  induction n generalizing i with
  | zero => exact next
  | succ n ih =>
    rw [validIndex,Bool.and_eq_true] at h
    intro j hj lt
    rcases Nat.eq_or_lt_of_le hj with rfl | l
    · exact h.1
    · exact ih h.2 (by rwa [show i+1+n = i+(n+1) by omega]) j l lt

private theorem blockID0 : validIndex 0 256 = true := by decide +kernel
private theorem blockID256 : validIndex 256 256 = true := by decide +kernel
private theorem blockID512 : validIndex 512 256 = true := by decide +kernel
private theorem blockID768 : validIndex 768 256 = true := by decide +kernel
private theorem blockID1024 : validIndex 1024 256 = true := by decide +kernel
private theorem blockID1280 : validIndex 1280 256 = true := by decide +kernel
private theorem blockID1536 : validIndex 1536 256 = true := by decide +kernel
private theorem blockID1792 : validIndex 1792 256 = true := by decide +kernel
private theorem blockID2048 : validIndex 2048 256 = true := by decide +kernel
private theorem blockID2304 : validIndex 2304 256 = true := by decide +kernel
private theorem blockID2560 : validIndex 2560 256 = true := by decide +kernel
private theorem blockID2816 : validIndex 2816 256 = true := by decide +kernel
private theorem blockID3072 : validIndex 3072 256 = true := by decide +kernel
private theorem blockID3328 : validIndex 3328 256 = true := by decide +kernel
private theorem blockID3584 : validIndex 3584 256 = true := by decide +kernel
private theorem blockID3840 : validIndex 3840 256 = true := by decide +kernel
private theorem blockID4096 : validIndex 4096 256 = true := by decide +kernel
private theorem blockID4352 : validIndex 4352 256 = true := by decide +kernel
private theorem blockID4608 : validIndex 4608 256 = true := by decide +kernel
private theorem blockID4864 : validIndex 4864 256 = true := by decide +kernel
private theorem blockID5120 : validIndex 5120 256 = true := by decide +kernel
private theorem blockID5376 : validIndex 5376 256 = true := by decide +kernel
private theorem blockID5632 : validIndex 5632 256 = true := by decide +kernel
private theorem blockID5888 : validIndex 5888 256 = true := by decide +kernel
private theorem blockID6144 : validIndex 6144 256 = true := by decide +kernel
private theorem blockID6400 : validIndex 6400 256 = true := by decide +kernel
private theorem blockID6656 : validIndex 6656 256 = true := by decide +kernel
private theorem blockID6912 : validIndex 6912 256 = true := by decide +kernel
private theorem blockID7168 : validIndex 7168 256 = true := by decide +kernel
private theorem blockID7424 : validIndex 7424 256 = true := by decide +kernel
private theorem blockID7680 : validIndex 7680 256 = true := by decide +kernel
private theorem blockID7936 : validIndex 7936 256 = true := by decide +kernel
private theorem blockID8192 : validIndex 8192 256 = true := by decide +kernel
private theorem blockID8448 : validIndex 8448 256 = true := by decide +kernel
private theorem blockID8704 : validIndex 8704 256 = true := by decide +kernel
private theorem blockID8960 : validIndex 8960 256 = true := by decide +kernel
private theorem blockID9216 : validIndex 9216 256 = true := by decide +kernel
private theorem blockID9472 : validIndex 9472 256 = true := by decide +kernel
private theorem blockID9728 : validIndex 9728 256 = true := by decide +kernel
private theorem blockID9984 : validIndex 9984 256 = true := by decide +kernel
private theorem blockID10240 : validIndex 10240 256 = true := by decide +kernel
private theorem blockID10496 : validIndex 10496 256 = true := by decide +kernel
private theorem blockID10752 : validIndex 10752 256 = true := by decide +kernel
private theorem blockID11008 : validIndex 11008 256 = true := by decide +kernel
private theorem blockID11264 : validIndex 11264 256 = true := by decide +kernel
private theorem blockID11520 : validIndex 11520 256 = true := by decide +kernel
private theorem blockID11776 : validIndex 11776 256 = true := by decide +kernel
private theorem blockID12032 : validIndex 12032 256 = true := by decide +kernel
private theorem blockID12288 : validIndex 12288 256 = true := by decide +kernel
private theorem blockID12544 : validIndex 12544 256 = true := by decide +kernel
private theorem blockID12800 : validIndex 12800 256 = true := by decide +kernel
private theorem blockID13056 : validIndex 13056 256 = true := by decide +kernel
private theorem blockID13312 : validIndex 13312 256 = true := by decide +kernel
private theorem blockID13568 : validIndex 13568 256 = true := by decide +kernel
private theorem blockID13824 : validIndex 13824 256 = true := by decide +kernel
private theorem blockID14080 : validIndex 14080 256 = true := by decide +kernel
private theorem blockID14336 : validIndex 14336 256 = true := by decide +kernel
private theorem blockID14592 : validIndex 14592 256 = true := by decide +kernel
private theorem blockID14848 : validIndex 14848 256 = true := by decide +kernel
private theorem blockID15104 : validIndex 15104 256 = true := by decide +kernel
private theorem blockID15360 : validIndex 15360 256 = true := by decide +kernel
private theorem blockID15616 : validIndex 15616 256 = true := by decide +kernel
private theorem blockID15872 : validIndex 15872 256 = true := by decide +kernel
private theorem blockID16128 : validIndex 16128 256 = true := by decide +kernel
private theorem blockID16384 : validIndex 16384 256 = true := by decide +kernel
private theorem blockID16640 : validIndex 16640 256 = true := by decide +kernel
private theorem blockID16896 : validIndex 16896 256 = true := by decide +kernel
private theorem blockID17152 : validIndex 17152 256 = true := by decide +kernel
private theorem blockID17408 : validIndex 17408 256 = true := by decide +kernel
private theorem blockID17664 : validIndex 17664 256 = true := by decide +kernel
private theorem blockID17920 : validIndex 17920 256 = true := by decide +kernel
private theorem blockID18176 : validIndex 18176 256 = true := by decide +kernel
private theorem blockID18432 : validIndex 18432 256 = true := by decide +kernel
private theorem blockID18688 : validIndex 18688 256 = true := by decide +kernel
private theorem blockID18944 : validIndex 18944 256 = true := by decide +kernel
private theorem blockID19200 : validIndex 19200 256 = true := by decide +kernel
private theorem blockID19456 : validIndex 19456 256 = true := by decide +kernel
private theorem blockID19712 : validIndex 19712 256 = true := by decide +kernel
private theorem blockID19968 : validIndex 19968 256 = true := by decide +kernel
private theorem blockID20224 : validIndex 20224 256 = true := by decide +kernel
private theorem blockID20480 : validIndex 20480 256 = true := by decide +kernel
private theorem blockID20736 : validIndex 20736 256 = true := by decide +kernel
private theorem blockID20992 : validIndex 20992 256 = true := by decide +kernel
private theorem blockID21248 : validIndex 21248 256 = true := by decide +kernel
private theorem blockID21504 : validIndex 21504 256 = true := by decide +kernel
private theorem blockID21760 : validIndex 21760 256 = true := by decide +kernel
private theorem blockID22016 : validIndex 22016 256 = true := by decide +kernel
private theorem blockID22272 : validIndex 22272 256 = true := by decide +kernel
private theorem blockID22528 : validIndex 22528 256 = true := by decide +kernel
private theorem blockID22784 : validIndex 22784 256 = true := by decide +kernel
private theorem blockID23040 : validIndex 23040 256 = true := by decide +kernel
private theorem blockID23296 : validIndex 23296 256 = true := by decide +kernel
private theorem blockID23552 : validIndex 23552 256 = true := by decide +kernel
private theorem blockID23808 : validIndex 23808 256 = true := by decide +kernel
private theorem blockID24064 : validIndex 24064 256 = true := by decide +kernel
private theorem blockID24320 : validIndex 24320 256 = true := by decide +kernel
private theorem blockID24576 : validIndex 24576 256 = true := by decide +kernel
private theorem blockID24832 : validIndex 24832 256 = true := by decide +kernel
private theorem blockID25088 : validIndex 25088 256 = true := by decide +kernel
private theorem blockID25344 : validIndex 25344 256 = true := by decide +kernel
private theorem blockID25600 : validIndex 25600 256 = true := by decide +kernel
private theorem blockID25856 : validIndex 25856 256 = true := by decide +kernel
private theorem blockID26112 : validIndex 26112 256 = true := by decide +kernel
private theorem blockID26368 : validIndex 26368 256 = true := by decide +kernel
private theorem blockID26624 : validIndex 26624 256 = true := by decide +kernel
private theorem blockID26880 : validIndex 26880 256 = true := by decide +kernel
private theorem blockID27136 : validIndex 27136 256 = true := by decide +kernel
private theorem blockID27392 : validIndex 27392 256 = true := by decide +kernel
private theorem blockID27648 : validIndex 27648 256 = true := by decide +kernel
private theorem blockID27904 : validIndex 27904 256 = true := by decide +kernel
private theorem blockID28160 : validIndex 28160 256 = true := by decide +kernel
private theorem blockID28416 : validIndex 28416 256 = true := by decide +kernel
private theorem blockID28672 : validIndex 28672 256 = true := by decide +kernel
private theorem blockID28928 : validIndex 28928 256 = true := by decide +kernel
private theorem blockID29184 : validIndex 29184 256 = true := by decide +kernel
private theorem blockID29440 : validIndex 29440 256 = true := by decide +kernel
private theorem blockID29696 : validIndex 29696 256 = true := by decide +kernel
private theorem blockID29952 : validIndex 29952 256 = true := by decide +kernel
private theorem blockID30208 : validIndex 30208 256 = true := by decide +kernel
private theorem blockID30464 : validIndex 30464 256 = true := by decide +kernel
private theorem blockID30720 : validIndex 30720 256 = true := by decide +kernel
private theorem blockID30976 : validIndex 30976 256 = true := by decide +kernel
private theorem blockID31232 : validIndex 31232 256 = true := by decide +kernel
private theorem blockID31488 : validIndex 31488 256 = true := by decide +kernel
private theorem blockID31744 : validIndex 31744 256 = true := by decide +kernel
private theorem blockID32000 : validIndex 32000 256 = true := by decide +kernel
private theorem blockID32256 : validIndex 32256 256 = true := by decide +kernel
private theorem blockID32512 : validIndex 32512 256 = true := by decide +kernel

theorem indicesOK : Indices 0 :=
  combineIDs blockID0 (
  combineIDs blockID256 (
  combineIDs blockID512 (
  combineIDs blockID768 (
  combineIDs blockID1024 (
  combineIDs blockID1280 (
  combineIDs blockID1536 (
  combineIDs blockID1792 (
  combineIDs blockID2048 (
  combineIDs blockID2304 (
  combineIDs blockID2560 (
  combineIDs blockID2816 (
  combineIDs blockID3072 (
  combineIDs blockID3328 (
  combineIDs blockID3584 (
  combineIDs blockID3840 (
  combineIDs blockID4096 (
  combineIDs blockID4352 (
  combineIDs blockID4608 (
  combineIDs blockID4864 (
  combineIDs blockID5120 (
  combineIDs blockID5376 (
  combineIDs blockID5632 (
  combineIDs blockID5888 (
  combineIDs blockID6144 (
  combineIDs blockID6400 (
  combineIDs blockID6656 (
  combineIDs blockID6912 (
  combineIDs blockID7168 (
  combineIDs blockID7424 (
  combineIDs blockID7680 (
  combineIDs blockID7936 (
  combineIDs blockID8192 (
  combineIDs blockID8448 (
  combineIDs blockID8704 (
  combineIDs blockID8960 (
  combineIDs blockID9216 (
  combineIDs blockID9472 (
  combineIDs blockID9728 (
  combineIDs blockID9984 (
  combineIDs blockID10240 (
  combineIDs blockID10496 (
  combineIDs blockID10752 (
  combineIDs blockID11008 (
  combineIDs blockID11264 (
  combineIDs blockID11520 (
  combineIDs blockID11776 (
  combineIDs blockID12032 (
  combineIDs blockID12288 (
  combineIDs blockID12544 (
  combineIDs blockID12800 (
  combineIDs blockID13056 (
  combineIDs blockID13312 (
  combineIDs blockID13568 (
  combineIDs blockID13824 (
  combineIDs blockID14080 (
  combineIDs blockID14336 (
  combineIDs blockID14592 (
  combineIDs blockID14848 (
  combineIDs blockID15104 (
  combineIDs blockID15360 (
  combineIDs blockID15616 (
  combineIDs blockID15872 (
  combineIDs blockID16128 (
  combineIDs blockID16384 (
  combineIDs blockID16640 (
  combineIDs blockID16896 (
  combineIDs blockID17152 (
  combineIDs blockID17408 (
  combineIDs blockID17664 (
  combineIDs blockID17920 (
  combineIDs blockID18176 (
  combineIDs blockID18432 (
  combineIDs blockID18688 (
  combineIDs blockID18944 (
  combineIDs blockID19200 (
  combineIDs blockID19456 (
  combineIDs blockID19712 (
  combineIDs blockID19968 (
  combineIDs blockID20224 (
  combineIDs blockID20480 (
  combineIDs blockID20736 (
  combineIDs blockID20992 (
  combineIDs blockID21248 (
  combineIDs blockID21504 (
  combineIDs blockID21760 (
  combineIDs blockID22016 (
  combineIDs blockID22272 (
  combineIDs blockID22528 (
  combineIDs blockID22784 (
  combineIDs blockID23040 (
  combineIDs blockID23296 (
  combineIDs blockID23552 (
  combineIDs blockID23808 (
  combineIDs blockID24064 (
  combineIDs blockID24320 (
  combineIDs blockID24576 (
  combineIDs blockID24832 (
  combineIDs blockID25088 (
  combineIDs blockID25344 (
  combineIDs blockID25600 (
  combineIDs blockID25856 (
  combineIDs blockID26112 (
  combineIDs blockID26368 (
  combineIDs blockID26624 (
  combineIDs blockID26880 (
  combineIDs blockID27136 (
  combineIDs blockID27392 (
  combineIDs blockID27648 (
  combineIDs blockID27904 (
  combineIDs blockID28160 (
  combineIDs blockID28416 (
  combineIDs blockID28672 (
  combineIDs blockID28928 (
  combineIDs blockID29184 (
  combineIDs blockID29440 (
  combineIDs blockID29696 (
  combineIDs blockID29952 (
  combineIDs blockID30208 (
  combineIDs blockID30464 (
  combineIDs blockID30720 (
  combineIDs blockID30976 (
  combineIDs blockID31232 (
  combineIDs blockID31488 (
  combineIDs blockID31744 (
  combineIDs blockID32000 (
  combineIDs blockID32256 (
  combineIDs blockID32512 (by intro j hj lt; omega))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end DysonSix.Raw
