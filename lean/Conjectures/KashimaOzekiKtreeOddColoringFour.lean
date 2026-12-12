import Conjectures.KashimaOzekiKtreeOddColoringPins

/-! Width 4. A label is a small menu of parity signatures in byte lanes.
The first two signatures always differ by the two spare colors in every
lane. The auxiliary lists on pinned labels are shields indexed by omitted
slot. The labels are virtual: only dominance is needed, not realizability.
All data and all closure rules are checked below. -/

namespace KashimaOzekiKtreeOddColoring.Check.Four
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def L : Menu := [
  [0x10101010, 0x20202020]]

def M : Menu := [
  [0x10181818, 0x20282828, 0x10303030, 0x20303030],
  [0x14101414, 0x24202424, 0x30103030, 0x30203030],
  [0x12121012, 0x22222022, 0x30301030, 0x30302030],
  [0x11111110, 0x21212120, 0x30303010, 0x30303020]]

def E : Pins := [
  ([0x10080808, 0x20383838, 0x10202020, 0x10383838, 0x20080808, 0x20101010],
    [[7, 14, 38, 47], [7, 13, 37, 47], [7, 11, 35, 47], [7, 47]]),
  ([0x4100404, 0x34203434, 0x20102020, 0x34103434, 0x4200404, 0x10201010],
    [[11, 14, 42, 47], [11, 13, 41, 47], [11, 47], [7, 11, 35, 47]]),
  ([0x2021002, 0x32322032, 0x20201020, 0x32321032, 0x2022002, 0x10102010],
    [[13, 14, 44, 47], [13, 47], [11, 13, 41, 47], [7, 13, 37, 47]]),
  ([0x1010110, 0x31313120, 0x20202010, 0x31313110, 0x1010120, 0x10101020],
    [[14, 47], [13, 14, 44, 47], [11, 14, 42, 47], [7, 14, 38, 47]]),
  ([0x181818, 0x30282828, 0x282828, 0x303030, 0x30000000, 0x30181818],
    [[6, 15, 39, 46], [5, 15, 39, 45], [3, 15, 39, 43], [15, 39]]),
  ([0x14001414, 0x24302424, 0x24002424, 0x30003030, 0x300000, 0x14301414],
    [[10, 15, 43, 46], [9, 15, 43, 45], [15, 43], [3, 15, 39, 43]]),
  ([0x12120012, 0x22223022, 0x22220022, 0x30300030, 0x3000, 0x12123012],
    [[12, 15, 45, 46], [15, 45], [9, 15, 43, 45], [5, 15, 39, 45]]),
  ([0x11111100, 0x21212130, 0x21212100, 0x30303000, 0x30, 0x11111130],
    [[15, 46], [12, 15, 45, 46], [10, 15, 43, 46], [6, 15, 39, 46]])]

def R : Pins := [
  ([0x10181c1c, 0x20282c2c, 0x10183838, 0x10303434, 0x10303838, 0x20283838, 0x20303434, 0x20303838],
    [[2, 35, 38, 42], [1, 35, 37, 41], [3, 39, 43], [7, 47]]),
  ([0x14101c1c, 0x24202c2c, 0x14103434, 0x30103838, 0x30103434, 0x24203434, 0x30203838, 0x30203434],
    [[2, 35, 38, 42], [1, 35, 37, 41], [11, 47], [3, 39, 43]]),
  ([0x101a181a, 0x202a282a, 0x10381838, 0x10323032, 0x10383038, 0x20382838, 0x20323032, 0x20383038],
    [[4, 37, 38, 44], [5, 39, 45], [1, 35, 37, 41], [7, 47]]),
  ([0x121a101a, 0x222a202a, 0x12321032, 0x30381038, 0x30321032, 0x22322032, 0x30382038, 0x30322032],
    [[4, 37, 38, 44], [13, 47], [1, 35, 37, 41], [5, 39, 45]]),
  ([0x16101416, 0x26202426, 0x34101434, 0x32103032, 0x34103034, 0x34202434, 0x32203032, 0x34203034],
    [[8, 41, 42, 44], [9, 43, 45], [11, 47], [1, 35, 37, 41]]),
  ([0x16121016, 0x26222026, 0x32121032, 0x34301034, 0x32301032, 0x32222032, 0x34302034, 0x32302032],
    [[8, 41, 42, 44], [13, 47], [9, 43, 45], [1, 35, 37, 41]]),
  ([0x10191918, 0x20292928, 0x10383818, 0x10313130, 0x10383830, 0x20383828, 0x20313130, 0x20383830],
    [[6, 39, 46], [4, 37, 38, 44], [2, 35, 38, 42], [7, 47]]),
  ([0x11191910, 0x21292920, 0x11313110, 0x30383810, 0x30313110, 0x21313120, 0x30383820, 0x30313120],
    [[14, 47], [4, 37, 38, 44], [2, 35, 38, 42], [6, 39, 46]]),
  ([0x15101514, 0x25202524, 0x34103414, 0x31103130, 0x34103430, 0x34203424, 0x31203130, 0x34203430],
    [[10, 43, 46], [8, 41, 42, 44], [11, 47], [2, 35, 38, 42]]),
  ([0x15111510, 0x25212520, 0x31113110, 0x34303410, 0x31303110, 0x31213120, 0x34303420, 0x31303120],
    [[14, 47], [8, 41, 42, 44], [10, 43, 46], [2, 35, 38, 42]]),
  ([0x13131012, 0x23232022, 0x32321012, 0x31311030, 0x32321030, 0x32322022, 0x31312030, 0x32322030],
    [[12, 45, 46], [13, 47], [8, 41, 42, 44], [4, 37, 38, 44]]),
  ([0x13131110, 0x23232120, 0x31311110, 0x32323010, 0x31313010, 0x31312120, 0x32323020, 0x31313020],
    [[14, 47], [12, 45, 46], [8, 41, 42, 44], [4, 37, 38, 44]]),
  ([0x14181c1c, 0x24282c2c, 0x14303434, 0x24303434, 0x30183838, 0x30283838, 0x30301010],
    [[2, 35, 38, 42], [1, 35, 37, 41], [3, 39, 43], [3, 39, 43]]),
  ([0x121a181a, 0x222a282a, 0x12323032, 0x22323032, 0x30381838, 0x30382838, 0x30103010],
    [[4, 37, 38, 44], [5, 39, 45], [1, 35, 37, 41], [5, 39, 45]]),
  ([0x16121416, 0x26222426, 0x32123032, 0x32223032, 0x34301434, 0x34302434, 0x10303010],
    [[8, 41, 42, 44], [9, 43, 45], [9, 43, 45], [1, 35, 37, 41]]),
  ([0x11191918, 0x21292928, 0x11313130, 0x21313130, 0x30383818, 0x30383828, 0x30101030],
    [[6, 39, 46], [4, 37, 38, 44], [2, 35, 38, 42], [6, 39, 46]]),
  ([0x15111514, 0x25212524, 0x31113130, 0x31213130, 0x34303414, 0x34303424, 0x10301030],
    [[10, 43, 46], [8, 41, 42, 44], [10, 43, 46], [2, 35, 38, 42]]),
  ([0x13131112, 0x23232122, 0x31311130, 0x31312130, 0x32323012, 0x32323022, 0x10103030],
    [[12, 45, 46], [12, 45, 46], [8, 41, 42, 44], [4, 37, 38, 44]]),
  ([0x3c3c, 0x30300c0c, 0x14333436, 0x14391c3c, 0x143a1c1e, 0x24333436, 0x243a2c2e],
    [[34], [41], [33], [39]]),
  ([0x3c3c, 0x30300c0c, 0x3318383a, 0x35181c3c, 0x36181c1e, 0x3328383a, 0x36282c2e],
    [[34], [37], [43], [33]]),
  ([0x3a003a, 0x300a300a, 0x12323536, 0x121a393a, 0x121a3c1e, 0x22323536, 0x222a3c2e],
    [[36], [33], [41], [39]]),
  ([0x3a003a, 0x300a300a, 0x3538183c, 0x331a183a, 0x361a181e, 0x3538283c, 0x362a282e],
    [[36], [45], [35], [33]]),
  ([0x36000036, 0x6303006, 0x3212393a, 0x16123536, 0x16123c1e, 0x3222393a, 0x26223c2e],
    [[40], [33], [43], [37]]),
  ([0x36000036, 0x6303006, 0x3439143c, 0x16331436, 0x163a141e, 0x3439243c, 0x263a242e],
    [[40], [45], [33], [35]]),
  ([0x3c3c, 0x30300c0c, 0x14333534, 0x143a3c1c, 0x14391d1c, 0x24333534, 0x24392d2c],
    [[42], [33], [34], [39]]),
  ([0x3c3c, 0x30300c0c, 0x33183938, 0x36183c1c, 0x35181d1c, 0x33283938, 0x35282d2c],
    [[38], [33], [43], [34]]),
  ([0x393900, 0x30090930, 0x11313536, 0x1119393a, 0x11191d3c, 0x21313536, 0x21292d3c],
    [[34], [36], [42], [39]]),
  ([0x393900, 0x30090930, 0x36383c18, 0x33193918, 0x35191d18, 0x36383c28, 0x35292d28],
    [[46], [36], [35], [34]]),
  ([0x35003500, 0x5300530, 0x3111393a, 0x15113536, 0x15111d3c, 0x3121393a, 0x25212d3c],
    [[34], [40], [43], [38]]),
  ([0x35003500, 0x5300530, 0x343a3c14, 0x15333514, 0x15391d14, 0x343a3c24, 0x25392d24],
    [[46], [40], [34], [35]]),
  ([0x3a003a, 0x300a300a, 0x12333532, 0x123a3c1a, 0x121b391a, 0x22333532, 0x222b392a],
    [[44], [36], [33], [39]]),
  ([0x3a003a, 0x300a300a, 0x35391838, 0x363a181a, 0x331b181a, 0x35392838, 0x332b282a],
    [[38], [45], [33], [36]]),
  ([0x393900, 0x30090930, 0x11333136, 0x1139193c, 0x111b193a, 0x21333136, 0x212b293a],
    [[36], [44], [34], [39]]),
  ([0x393900, 0x30090930, 0x363a3818, 0x35391918, 0x331b1918, 0x363a3828, 0x332b2928],
    [[46], [37], [34], [36]]),
  ([0x33330000, 0x3033030, 0x3139113c, 0x13331136, 0x131b113a, 0x3139213c, 0x232b213a],
    [[36], [45], [40], [38]]),
  ([0x33330000, 0x3033030, 0x323a3c12, 0x13333512, 0x131b3912, 0x323a3c22, 0x232b3922],
    [[46], [36], [40], [37]]),
  ([0x36000036, 0x6303006, 0x33123932, 0x36123c16, 0x17123516, 0x33223932, 0x27223526],
    [[44], [40], [43], [33]]),
  ([0x36000036, 0x6303006, 0x35391434, 0x363a1416, 0x17331416, 0x35392434, 0x27332426],
    [[42], [45], [40], [33]]),
  ([0x35003500, 0x5300530, 0x3311313a, 0x3511153c, 0x17111536, 0x3321313a, 0x27212536],
    [[40], [44], [43], [34]]),
  ([0x35003500, 0x5300530, 0x363a3414, 0x35391514, 0x17331514, 0x363a3424, 0x27332524],
    [[46], [41], [40], [34]]),
  ([0x33330000, 0x3033030, 0x3531113c, 0x3313113a, 0x17131136, 0x3531213c, 0x27232136],
    [[40], [45], [42], [36]]),
  ([0x33330000, 0x3033030, 0x36323c12, 0x33133912, 0x17133512, 0x36323c22, 0x27233522],
    [[46], [40], [41], [36]]),
  ([0x3c3c, 0x30300c0c, 0x14333536, 0x14391d3c, 0x143a3c1e, 0x24333536, 0x24392d3c, 0x243a3c2e],
    [[34, 40], [33, 40], [33, 34, 40], [39]]),
  ([0x3c3c, 0x30300c0c, 0x3318393a, 0x35181d3c, 0x36183c1e, 0x3328393a, 0x35282d3c, 0x36283c2e],
    [[34, 36], [33, 36], [43], [33, 34, 36]]),
  ([0x3a003a, 0x300a300a, 0x12333536, 0x121b393a, 0x123a3c1e, 0x22333536, 0x222b393a, 0x223a3c2e],
    [[36, 40], [33, 36, 40], [33, 40], [39]]),
  ([0x3a003a, 0x300a300a, 0x3539183c, 0x331b183a, 0x363a181e, 0x3539283c, 0x332b283a, 0x363a282e],
    [[34, 36], [45], [33, 34], [33, 34, 36]]),
  ([0x36000036, 0x6303006, 0x3312393a, 0x17123536, 0x36123c1e, 0x3322393a, 0x27223536, 0x36223c2e],
    [[36, 40], [33, 36, 40], [43], [33, 36]]),
  ([0x36000036, 0x6303006, 0x3539143c, 0x17331436, 0x363a141e, 0x3539243c, 0x27332436, 0x363a242e],
    [[34, 40], [45], [33, 34, 40], [33, 34]]),
  ([0x393900, 0x30090930, 0x11333536, 0x111b393a, 0x11391d3c, 0x21333536, 0x212b393a, 0x21392d3c],
    [[34, 36, 40], [36, 40], [34, 40], [39]]),
  ([0x393900, 0x30090930, 0x363a3c18, 0x331b3918, 0x35391d18, 0x363a3c28, 0x332b3928, 0x35392d28],
    [[46], [33, 36], [33, 34], [33, 34, 36]]),
  ([0x35003500, 0x5300530, 0x3311393a, 0x17113536, 0x35111d3c, 0x3321393a, 0x27213536, 0x35212d3c],
    [[34, 36, 40], [36, 40], [43], [34, 36]]),
  ([0x35003500, 0x5300530, 0x363a3c14, 0x17333514, 0x35391d14, 0x363a3c24, 0x27333524, 0x35392d24],
    [[46], [33, 40], [33, 34, 40], [33, 34]]),
  ([0x33330000, 0x3033030, 0x3539113c, 0x17331136, 0x331b113a, 0x3539213c, 0x27332136, 0x332b213a],
    [[34, 36, 40], [45], [34, 40], [34, 36]]),
  ([0x33330000, 0x3033030, 0x363a3c12, 0x17333512, 0x331b3912, 0x363a3c22, 0x27333522, 0x332b3922],
    [[46], [33, 36, 40], [33, 40], [33, 36]])]

def A := L ++ M ++ (tracks E ++ tracks R)
def D : Menu := [0] :: A
def P := E ++ R
def G := L ++ M ++ tracks E


theorem act : A.all (active 4) := by decide +kernel
theorem ends : D.all (terminal 4) := by decide +kernel
theorem kill : (tracks R).all (kills 4) := by decide +kernel
theorem merge : joins 4 D G G := by decide +kernel
theorem solo : one 4 D A := by decide +kernel
theorem double : both 4 D (L ++ M) := by decide +kernel
theorem armor : P.all (armed 4) := by decide +kernel
theorem small : tails 4 D L := by decide +kernel

/-- Kernel reductions are deliberately bounded per declaration. -/
@[irreducible] def AllGood {α : Type} (x : List α) (f : α → Bool) : Prop := x.all f = true

theorem joinChecks {α : Type} {X Y : List α} {f : α → Bool}
    (x : AllGood X f) (y : AllGood Y f) : AllGood (X ++ Y) f := by
  unfold AllGood at *
  simp [List.all_append,x,y]

def B := M ++ (tracks E ++ tracks R)

private theorem duo0 : AllGood ((P.drop 0).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo4 : AllGood ((P.drop 4).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo8 : AllGood ((P.drop 8).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo12 : AllGood ((P.drop 12).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo16 : AllGood ((P.drop 16).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo20 : AllGood ((P.drop 20).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo24 : AllGood ((P.drop 24).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo28 : AllGood ((P.drop 28).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo32 : AllGood ((P.drop 32).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo36 : AllGood ((P.drop 36).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo40 : AllGood ((P.drop 40).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo44 : AllGood ((P.drop 44).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo48 : AllGood ((P.drop 48).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo52 : AllGood ((P.drop 52).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo56 : AllGood ((P.drop 56).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel
private theorem duo60 : AllGood ((P.drop 60).take 4) (screen 4 D A) := by unfold AllGood; decide +kernel

theorem duo : AllGood P (screen 4 D A) := by
  have h := (joinChecks (joinChecks (joinChecks (joinChecks duo0 duo4) (joinChecks duo8 duo12)) (joinChecks (joinChecks duo16 duo20) (joinChecks duo24 duo28))) (joinChecks (joinChecks (joinChecks duo32 duo36) (joinChecks duo40 duo44)) (joinChecks (joinChecks duo48 duo52) (joinChecks duo56 duo60))))
  exact h

private theorem fans0 : AllGood ((B.drop 0).take 15) (trySweep 4) := by unfold AllGood; decide +kernel
private theorem fans15 : AllGood ((B.drop 15).take 15) (trySweep 4) := by unfold AllGood; decide +kernel
private theorem fans30 : AllGood ((B.drop 30).take 15) (trySweep 4) := by unfold AllGood; decide +kernel
private theorem fans45 : AllGood ((B.drop 45).take 15) (trySweep 4) := by unfold AllGood; decide +kernel
private theorem fans60 : AllGood ((B.drop 60).take 15) (trySweep 4) := by unfold AllGood; decide +kernel

theorem fans : AllGood B (trySweep 4) := by
  have h := (joinChecks (joinChecks fans0 fans15) (joinChecks fans30 (joinChecks fans45 fans60)))
  exact h

def proof : Closure 4 :=
  certify geo4 L M E R act ends kill merge solo double armor (by simpa only [AllGood, P, A, D] using duo)
    (by simpa only [AllGood, B] using fans) small
end KashimaOzekiKtreeOddColoring.Check.Four

namespace KashimaOzekiKtreeOddColoring

/-- Kashima–Ozeki, width four, with no bound on the number of vertices. -/
theorem odd_six {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : KTree G 4) : OddColorable G 6 :=
  Check.Four.proof.color h

end KashimaOzekiKtreeOddColoring

