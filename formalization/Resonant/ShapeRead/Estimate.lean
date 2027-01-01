module
public import Resonant.ShapeRead.Linear

@[expose] public noncomputable section
namespace Corner.ShapeRead
open Set Filter Topology Metric MeasureTheory Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeBox (Hub)
open ShapeOrbit (observe)
open Orbit (translate grad action coefficientX coefficientZ localTest)
variable {i j k l m n : ℕ} {x z t : ℝ} {p q : Plane} {f : Wave} {y : Hub} {u : H}
  {W : Plane → Wave} {G : Hub → H} {ι : Type} {R : Regime ι} {b : Bool}
variable {V U : Plane → Wave} {c C D : ℝ} {α : ℂ}

lemma Valid.wave_add (hf : Valid W) (hg : Valid V) (k l : ℕ) :
    wave (W+V) k l = wave W k l + wave V k l := by
  funext z x
  let F := fun r => (sample W (z,x) r,sample V (z,x) r)
  have h : ContDiffAt ℝ ∞ F 0 := (hf.sample_at _).prodMk (hg.sample_at _)
  let L := ContinuousLinearMap.fst ℝ ℂ ℂ
  let M := ContinuousLinearMap.snd ℝ ℂ ℂ
  have h₁ := twice h (hf.sample_at (z,x)) L (ContinuousLinearMap.id ℝ ℂ)
    EventuallyEq.rfl k l
  have h₂ := twice h (hg.sample_at (z,x)) M (ContinuousLinearMap.id ℝ ℂ)
    EventuallyEq.rfl k l
  have h₃ := twice h ((hf.add hg).sample_at (z,x)) (L+M) (ContinuousLinearMap.id ℝ ℂ)
    EventuallyEq.rfl k l
  have he := h₃.eq_of_nhds.symm.trans (congrArg₂ (· + ·) h₁.eq_of_nhds h₂.eq_of_nhds)
  simpa only [Function.comp_apply,sectionD,sample,Prod.fst_zero,Prod.snd_zero,add_zero,
    ContinuousLinearMap.id_apply,wave,Pi.add_apply] using he

structure Estimate (W : Plane → Wave) (i j k l : ℕ) (c : ℝ) : Prop where
  valid : Valid W
  error : WaveError (wave W k l) i j c

lemma Estimate.mono (h : Estimate W i j k l c) (he : c ≤ C) : Estimate W i j k l C :=
  ⟨h.valid,fun z x => (h.error z x).trans he⟩

lemma Estimate.congr (h : Estimate W i j k l c) (he : W =ᶠ[𝓝 0] V) :
    Estimate V i j k l c :=
  ⟨h.valid.congr he,by rw [← wave_congr he];exact h.error⟩

lemma Estimate.smul (h : Estimate W i j k l c) (α : ℂ) :
    Estimate (α • W) i j k l (‖α‖*c) := by
  refine ⟨h.valid.smul α,?_⟩
  rw [h.valid.wave_smul]
  intro z x
  change _ * ‖iteratedFDeriv ℝ i (α • Function.uncurry (wave W k l)) (z,x)‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((h.valid.wave_at k l _).of_le (by simp)),
    norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.error z x) (norm_nonneg _)

lemma Estimate.add (h : Estimate W i j k l c) (h' : Estimate V i j k l C) :
    Estimate (W+V) i j k l (c+C) := by
  refine ⟨h.valid.add h'.valid,?_⟩
  rw [h.valid.wave_add h'.valid]
  intro z x
  change _ * ‖iteratedFDeriv ℝ i
    (Function.uncurry (wave W k l) + Function.uncurry (wave V k l)) (z,x)‖ ≤ _
  rw [iteratedFDeriv_add_apply ((h.valid.wave_at k l _).of_le (by simp))
    ((h'.valid.wave_at k l _).of_le (by simp))]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity : 0 ≤ (1+|z|)^j)).trans
  rw [mul_add]
  exact add_le_add (h.error z x) (h'.error z x)

end Corner.ShapeRead
