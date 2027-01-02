module
public import Resonant.Locality.Anchor

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


open Crossing Isolate RankOne
variable {H : ℕ → ℝ} {I : ℕ → ℕ} {L A : ℝ} {Y₀ W₀ : ℕ → Field N} {α₀ β₀ : ℕ → ℝ}

lemma Anchor.retain (ht : Anchor B U h L A i b φ) (hr : At B' V h)
    (he : Nearby B B' U V h a (h^(L+1))) (ha : h^L ≤ a/2) (hh : h ≤ 1/4) :
    ∀ j, j ≠ i → 3/2*h^L ≤ |level B' V j h| := by
  have hp := Real.rpow_pos_of_pos hr.pos L
  intro j hj
  by_contra! hc
  have hl : level B' V j h ≤ a := by linarith [le_abs_self (level B' V j h)]
  have hd := he _ _ _ (ht.reg.ordered j) (hr.ordered j) (min_le_of_right_le hl)
  rw [Real.rpow_add_one hr.pos.ne'] at hd
  linarith only [ht.gap _ hj,hd,hc,mul_le_mul_of_nonneg_left hh hp.le,hp,
    abs_sub_abs_le_abs_sub (level B U j h) (level B' V j h)]

def other (B' : Base N) (V : Family N) (H : ℕ → ℝ) (I : ℕ → ℕ) :=
  fun i => level B' V (I i) (H i)

namespace Bridge
variable (P : Bridge v B B' D U V U V univ a) (ha : a ≤ 1/2) (hh : Down H)
    (hL : 0 < L) (hα : SeqFlat H α₀)
    (ht : ∀ᶠ i in atTop, Anchor B U (H i) L A (I i) (α₀ i) (Y₀ i))
include P ha hh hL ht

lemma align_centers :
    ∃ W₀, Aligned (centers hh) v B B' D U V U V univ a L (fun i => I i + 1) α₀
      (other B' V H I) Y₀ W₀ := by
  have hs : Along (centers hh) univ := Eventually.of_forall fun _ => mem_univ _
  have hr := regular_at B' P.right.ref.1 hh
  obtain ⟨W,hW⟩ := select_eventually (P := fun i ψ =>
    Mode B'.d (H i) (V (H i)) (other B' V H I i) ψ)
    (hr.mono fun i hi => (hi.ordered (I i)).1)
  refine ⟨W,P,hs,ha,hL,?_⟩
  filter_upwards [hr,ht,hW,P.select hs ha hL,
    ((centers hh).rpow hL).eventually (Iic_mem_nhds (half_pos P.left.pos))]
    with i hr ht hw hs ha
  refine ⟨hs _ _ _ (show Ordered B.d (H i) (U (H i)) (I i + 1) (α₀ i) from
    ht.value ▸ ht.reg.ordered _) (hr.ordered _) (min_le_of_left_le ?_) (Or.inl ht.separated),
    ht.mode,hw⟩
  change H i^L ≤ a/2 at ha
  linarith only [ht.center,le_abs_self (α₀ i),ha,P.left.pos]

lemma retain_gap :
    ∀ᶠ i in atTop, ∀ j, j ≠ I i → 3/2*H i^L ≤ |level B' V j (H i)| := by
  have hs : Along (centers hh) univ := Eventually.of_forall fun _ => mem_univ _
  filter_upwards [ht,regular_at B' P.right.ref.1 hh,P.nearby hs ha (L+1),
    ((centers hh).rpow hL).eventually (Iic_mem_nhds (half_pos P.left.pos)),
    hh.2.2.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with i ht hr he hb hi
  exact ht.retain hr he hb hi

include hα

lemma carry :
    SeqFlat H (other B' V H I) ∧ ∀ᶠ i in atTop,
    Margin B' V (H i) (I i) (2*H i^L) ∧
    (∀ j, j ≠ I i → 3/2*H i^L ≤ |level B' V j (H i)|) ∧
    ∃ ψ, Mode B'.d (H i) (V (H i)) (other B' V H I i) ψ ∧ 3/2*H i^A ≤ cube B'.d ψ := by
  obtain ⟨W,hW⟩ := P.align_centers ha hh hL ht
  have hb : Cost (centers hh) true (other B' V H I) := by
    refine ((flat_centers hh hα).sub hW.close).congr ?_
    exact Eventually.of_forall fun _ => by ring
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min B.ok.tube.1 B'.ok.tube.1)
  obtain ⟨b,hb',hb''⟩ := exists_between hc
  obtain ⟨f,hf⟩ := cut B.ok P.left.label hb' hb'' (lt_min_iff.mp hc').1
  have hf' := P.slice hf (lt_min_iff.mp hc').2
  refine ⟨seq_centers hh hb,?_⟩
  filter_upwards [ht,hW.event,P.retain_gap ha hh hL ht,regular_at B' P.right.ref.1 hh,
    small hb L (show (0:ℝ) < 1/8 by norm_num),
    small (hW.cubic_close hf hf') A (show (0:ℝ) < 1/2 by norm_num)]
    with i hi hw hg hr hl he
  have hp := Real.rpow_pos_of_pos (hh.1 i) L
  rw [Real.norm_eq_abs] at hl he
  obtain ⟨hm,hm'⟩ := sign_mode hw.2.2 (show |choice (band B.d D b) Y₀ W i| = 1 from sign_abs ..)
  refine ⟨⟨hr,by positivity,?_,fun j hj => by linarith only [hg j hj]⟩,hg,_,hm,?_⟩
  · change |level B' V (I i) (H i)| < 1/8 * H i^L at hl
    linarith
  rw [hm']
  dsimp only [centers] at he
  linarith only [hi.lower,(abs_lt.mp he).2]

end Bridge

end Corner.Locality
