module
public import Resonant.Branches.Window
public import Resonant.Reduce.Bijection

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}
variable {A θ m : ℝ} {M : ℕ} {φ : Field N}

def Captures (B : Base N) (U : Family N) (j : ℕ) (h K T m t : ℝ) :=
  ∀ w : X B, ‖w‖ ≤ h^m →
    let l := timeH h t
    let v := vector B U j l
    let x := pair B v w
    pair B v v = 1 → FixedGraph (RankOne.op B U j l) v (err B U l) x w →
    |x| < h^T ∧ profile B U j l ((h^K)^4) x = w

def SmallRoot (B : Base N) (U : Family N) (j : ℕ) (h K m t : ℝ) :=
  ∀ y, y^2 = -minimumG B U j h (h^K) t →
    ‖profile B U j (timeH h t) ((h^K)^4) (inverseY B U j h (h^K) t y)‖ ≤ (timeH h t)^m

def Covers (B : Base N) (d' : Set (E N)) (U : Family N) (j : ℕ)
    (A : ℝ) (M : ℕ) (θ h K T m t : ℝ) :=
  Captures B U j h K T m t ∧ SmallRoot B U j h K (m₀ M θ) t ∧
    (∀ f, Layer B.d d' A M θ (timeH h t) f →
      ∀ x ∈ B.d.closed, |diff U (timeH h t) f x| < h^m) ∧
    ∀ f, Solves B.d (timeH h t) f →
      SupLE B.d (f-U (timeH h t)) ((timeH h t)^(1+m₀ M θ)) →
      Layer B.d d' A M θ (timeH h t) f

namespace Local
variable (s : Local B U j h L A₀ c K T q β p F W)
include s

lemma backward (ht : |t| ≤ h^p) (hc : Covers B D U j A M θ h K T m t)
    (hl : Layer B.d D A M θ (timeH h t) φ) :
    let χ := localChart B U j h K F W
    ∃ y, y^2 = -χ.m t ∧ Same B.d φ (χ.u t y) := by
  let l := timeH h t
  have hs := (s.zero_graph (ht.trans s.room.le)).sec
  have hf := hl.2.1.1
  have hr := diff_classical hf hs.reg.field
  let w := res B (classical_cont hr)
  have hw : Realizes B (diff U l φ) w := fun _ => rfl
  let x := pair B (vector B U j l) w
  obtain ⟨he,hg⟩ := hs.back hf hw
  obtain ⟨hx,hu⟩ := hc.1 w (hw.norm_lt (hc.2.2.1 _ hl)).le hs.unit he
  have hp := s.data.graph (ht.trans s.room.le) hx.le
  have hz : graphG B U j h ((h^K)^4) t x = 0 := by
    rw [graphG,reducedG,hu]
    exact hg
  let χ := localChart B U j h K F W
  have hχ := (s.data.complete (ht.trans s.room.le)).left x hx.le
  refine ⟨χ.Y t x,?_,?_⟩
  · have ha := Germ.Morse.Strip.square (s.data.tests t (ht.trans s.room.le)) hx.le
    change mass B U j h t * graphG B U j h ((h^K)^4) t x = χ.m t + (χ.Y t x)^2 at ha
    rw [hz,mul_zero] at ha
    exact eq_neg_of_add_eq_zero_right ha.symm
  · have hv : Realizes B (field W h t x) w := hu ▸ hp.rep
    change inverseY B U j h (h^K) t (χ.Y t x) = x at hχ
    change Same B.d φ (lift U l (field W h t (inverseY B U j h (h^K) t (χ.Y t x))))
    rw [hχ]
    simpa only [lift_diff U (show 0 < l from hf.1)] using lift_same (hw.eq hv) U l

lemma forward (ht : |t| ≤ h^p) (hc : Covers B D U j A M θ h K T m t)
    (hy : y^2 = -(localChart B U j h K F W).m t) :
    Layer B.d D A M θ (timeH h t) ((localChart B U j h K F W).u t y) := by
  apply hc.2.2.2 _ (s.solves (ht.trans s.room.le) hy)
  have hx := s.root_x (ht.trans s.room.le) hy
  have hg := s.data.graph (ht.trans s.room.le) hx.1.le
  have hp := hg.sec.reg.pos
  intro z hz
  let x := inverseY B U j h (h^K) t y
  change |(lift U (timeH h t) (field W h t x) - U (timeH h t)) z| ≤ _
  rw [lift,add_sub_cancel_left,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hp,
      Real.rpow_add hp,Real.rpow_one,hg.rep ⟨z,hz⟩,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm _ _).trans (hc.2.1 y hy)) hp.le

lemma slice (ht : |t| ≤ h^p) (hc : Covers B D U j A M θ h K T m t) :
    let χ := localChart B U j h K F W
    ExactSlice B.d D A M θ (timeH h t) (fun X => X^2 = -χ.m t) (χ.u t) := by
  refine ⟨fun _ hy => s.forward ht hc hy,fun f hf => ?_⟩
  obtain ⟨x,hx,he⟩ := s.backward ht hc hf
  exact ⟨x,⟨hx,he⟩,fun y hy => s.unique (ht.trans_lt s.room)
    (s.data.root_inside (ht.trans s.room.le) hx).le
    (s.data.root_inside (ht.trans s.room.le) hy.1).le (he.symm.trans hy.2)⟩

end Local

end Corner.Turning
