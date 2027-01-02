module
public import Resonant.RingGap.Segment

@[expose] public noncomputable section
namespace Corner.RingGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}

structure Stable (B : Base N) (D : Set (E N)) (V : Family N) (h L : ℝ) (i : ℕ) : Prop where
  reg : At B V h
  center : |level B V i h| < h^L/4
  gap : ∀ j, j ≠ i → 3/2*h^L ≤ |level B V j h|
  err : ∀ g, Remote B.d D h (V h) g → ∀ b, |b| ≤ 5/4*h^L → ∀ ψ, Mode B.d h g b ψ →
    ‖emb B (error B h (V h) g ψ)‖ < h^L/4

namespace Stable
variable (S : Stable B D V h L i)
include S

lemma bound (hg : Remote B.d D h (V h) g) (hb : |b| ≤ 5/4*h^L)
    (hm : Mode B.d h g b ψ) :
    |level B V i h - b| ≤ ‖emb B (error B h (V h) g ψ)‖ :=
  estimate S.reg S.gap (sample_unit B hm) (action S.reg hg.reg hm) hb (S.err g hg b hb ψ hm)

lemma interior (hg : Remote B.d D h (V h) g) (hb : |b| ≤ 5/4*h^L) (hm : Level B.d h g b) :
    |b| < h^L/2 := by
  obtain ⟨ψ,hψ⟩ := hm
  have hd := (S.bound hg hb hψ).trans_lt (S.err g hg b hb ψ hψ)
  rw [abs_sub_comm] at hd
  linarith only [abs_sub_abs_le_abs_sub b (level B V i h),hd,S.center]

lemma wall (hf : At B F h) (hg : Remote B.d D h (V h) (F h))
    (hs : s ∈ Icc (0:ℝ) 1) (j : ℕ) :
    |level B (segment V F s) j h| ≠ 5/4*h^L := by
  intro he
  have hb := S.interior (hg.segment_at S.reg hf hs) he.le ((at_seg S.reg hf s).ordered j).1
  linarith only [hb,he,Real.rpow_pos_of_pos S.reg.pos L]

lemma keep (hf : At B F h) (hg : Remote B.d D h (V h) (F h)) :
    |level B F i h| < 5/4*h^L := by
  by_contra! he
  have ht : 5/4*h^L ∈ Icc |level B (segment V F 0) i h| |level B (segment V F 1) i h| := by
    rw [start,finish]
    exact ⟨by linarith [S.center,Real.rpow_pos_of_pos S.reg.pos L],he⟩
  obtain ⟨s,hs,heq⟩ := isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) (segment_level S.reg hf i).abs.continuousOn ht
  exact S.wall hf hg hs i heq

lemma away (hf : At B F h) (hg : Remote B.d D h (V h) (F h)) (j : ℕ) (hj : j ≠ i) :
    5/4*h^L < |level B F j h| := by
  by_contra! he
  have ht : 5/4*h^L ∈ Icc |level B (segment V F 1) j h| |level B (segment V F 0) j h| := by
    rw [start,finish]
    exact ⟨he,by linarith [S.gap j hj,Real.rpow_pos_of_pos S.reg.pos L]⟩
  obtain ⟨s,hs,heq⟩ := isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one) (segment_level S.reg hf j).abs.continuousOn ht
  exact S.wall hf hg hs j heq

lemma below (hf : At B F h) (hg : Remote B.d D h (V h) (F h)) :
    Count B.d h (F h) (Iio (-(h^L))) i := by
  have hp := Real.rpow_pos_of_pos S.reg.pos L
  have hc := S.interior hg (S.keep hf hg).le (hf.ordered i).1
  have he : hf.spectrum.val ⁻¹' Iio (-(h^L)) = Iio i := by
    ext j
    change hf.spectrum.spec.val j < -(h^L) ↔ j < i
    rw [← hf.level]
    have mono : Monotone (fun n => level B F n h) := by
      intro l m hl
      simp only [hf.level]
      exact hf.spectrum.spec.mono hl
    constructor
    · intro hh
      by_contra! hij
      have hv : level B F i h ≤ level B F j h := mono hij
      linarith [neg_le_abs (level B F i h)]
    intro hj
    have hv : level B F j h ≤ level B F i h := mono hj.le
    rcases le_abs.mp (S.away hf hg j hj.ne).le with h₁ | h₂ <;>
      linarith [le_abs_self (level B F i h)]
  have ht := hf.spectrum.count (bddAbove_Iio (a := -(h^L)))
  rw [he] at ht
  simpa using ht

end Stable



lemma stable (hV : Reference v B.d D V) (hv : Calibrated v)
    (hl : Label B.d D) (hL : 0 < L)
    (hc : Cost R true (fun i => level B V (I i) (R.h i)))
    (hg : ∀ᶠ i in R.l, ∀ j, j ≠ I i → 3/2 * R.h i^L ≤ |level B V j (R.h i)|) :
    ∀ᶠ i in R.l, Stable B D V (R.h i) L (I i) := by
  have hp : (0:ℝ) < 1/4 := by norm_num
  filter_upwards [regular B hV.1 R,Isolate.small hc L hp,hg,defects R hV hv hl hL (L+1),
    shrink_bound R (lt_add_one L) 1 hp] with i hi h₁ h₂ h₃ h₄
  rw [Real.norm_eq_abs,one_div_mul_eq_div] at h₁
  rw [one_mul,one_div_mul_eq_div] at h₄
  exact ⟨hi,h₁,h₂,fun g hg b hb ψ hm => (h₃ _ hg _ hb _ hm).trans_lt h₄⟩

lemma retained (hV : Reference v B.d D V) (hv : Calibrated v)
    (hl : Label B.d D) (hL : 0 < L)
    (hc : Cost R true (fun i => level B V (I i) (R.h i)))
    (hg : ∀ᶠ i in R.l, Stable B D V (R.h i) L (I i))
    (hf : ∀ᶠ i in R.l, At B (Y i) (R.h i) ∧ Remote B.d D (R.h i) (V (R.h i)) (Y i (R.h i))) :
    Cost R true (fun i => level B (Y i) (I i) (R.h i)) := by
  have hd : Cost R true (fun i => level B V (I i) (R.h i) - level B (Y i) (I i) (R.h i)) := by
    intro K
    filter_upwards [hg,hf,defects R hV hv hl hL K] with i hi hh hk
    obtain ⟨ψ,hψ⟩ := (hh.1.ordered (I i)).1
    have h := (hi.keep hh.1 hh.2).le
    exact (hi.bound hh.2 h hψ).trans (hk _ hh.2 _ h _ hψ)
  simpa only [sub_sub_cancel] using hc.sub hd


end Corner.RingGap
