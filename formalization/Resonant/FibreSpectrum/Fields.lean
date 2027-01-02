module
public import Resonant.FibreSpectrum.Bound

@[expose] public noncomputable section
namespace Corner.FibreSpectrum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction
variable {D : Symmetries B} {A : Spectrum β U h} {i : ℕ}

lemma classical (A : Spectrum β U h) (he : Eigen β h A.base a v) :
    ∃ f, ClassicalField B.d f ∧ Reduce.Realizes B f v := by
  obtain ⟨w,hw,hw'⟩ := Acts.first he A.setup.pos
  let g : Field N := fun x => 1 / (β.field x)^2 * (a * w x)
  have hg : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 g x := by
    intro x hx
    exact ((contDiffAt_const.div ((β.smooth _ hx).pow 2)
      (pow_ne_zero _ (β.pos _ hx).ne')).of_le (by simp)).mul (contDiffAt_const.mul hw.contDiffAt)
  have hr : Reduce.Realizes B g (β.density * (a • v)) := by
    intro x
    simp only [g,hw',ContinuousMap.mul_apply,ContinuousMap.smul_apply,Weight.den,smul_eq_mul]
  obtain ⟨f,hf,hf',_⟩ := Acts.classical he A.setup.pos A.reg A.base_eq hg hr
  exact ⟨f,hf,hf'⟩

lemma mode (A : Spectrum β U h) (he : Eigen β h A.base a v)
    (ht : c h * β.mass v v = 1) (hf : ClassicalField B.d f) (hr : Reduce.Realizes B f v) :
    WMode B.d U β.field c h a f := by
  refine ⟨hf,(weighted_real β c h hr hr).trans ht,?_⟩
  intro x hx
  let y : B.d.closed := ⟨x,subset_closure hx⟩
  have hp := action_real A.setup.pos A.reg A.base_eq hf hr he y
  change (β.field y)^2 * P B.d h (U h) f y = a * f y
  rw [hp,ContinuousMap.mul_apply,Weight.den,ContinuousMap.smul_apply,smul_eq_mul,hr]
  have hq := β.pos y y.2
  field_simp

lemma realize (ht : Crossing.At B U h) (he : Eigen β h A.base a v)
    (hc : c h * β.mass v v = 1) :
    ∃ f, Smooth B.d.closed f ∧ Reduce.Realizes B f v ∧ WMode B.d U β.field c h a f := by
  obtain ⟨g,hg,hg'⟩ := classical A he
  obtain ⟨f,hs,hf,hf'⟩ := StaticFrames.regular ht (mode A he hc hg hg') hg'
  exact ⟨f,hs,hf',mode A he hc hf hf'⟩

structure FamilyOf (D : Symmetries B) (β : Weight B) (U : Family N) (c : Line)
    (h a : ℝ) (L : Fin k → ℝ) (W : Fin k → X B) (Y : Fin k → Field N) : Prop where
  atTime : Crossing.At B U h
  fixed : ∀ i, W i ∈ D.fixed
  rep : ∀ i, Reduce.Realizes B (Y i) (W i)
  reg : ∀ i, Smooth B.d.closed (Y i)
  level : ∀ i, |L i| ≤ a
  mode : ∀ i, WMode B.d U β.field c h (L i) (Y i)
  gram : ∀ i j, weighted B.d β.field c h (Y i) (Y j) = if i = j then 1 else 0

lemma fields (ht : Crossing.At B U h) (hb : β.vec ∈ D.fixed)
    (hu : LogBounds.ref B U h ∈ D.fixed) (ha : 0 < a) (hc : 0 < c h)
    (hh : Surplus D β (LogBounds.ref B U h) h a k) :
    ∃ L : Fin (k+1) → ℝ, ∃ W Y, FamilyOf D β U c h a L W Y := by
  obtain ⟨A⟩ := Cluster.spectrum β ht.pos ht.field
  rw [← A.ref_eq ht] at hu hh
  obtain ⟨L,W,hf⟩ := build hb hu ha hc hh
  choose Y hY hr hm using fun i => realize ht (hf.1 i).2.2
    (c := c) ((hf.2 i i).trans (if_pos rfl))
  exact ⟨L,W,Y,ht,fun i => (hf.1 i).1,hr,hY,fun i => (hf.1 i).2.1,hm,
    fun i j => (weighted_real _ _ _ (hr i) (hr j)).trans (hf.2 _ _)⟩

end Corner.FibreSpectrum
