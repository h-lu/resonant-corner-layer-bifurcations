module
public import Resonant.Lens.Global

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}
variable {V : OuterPath.Sequence N} {W : Profile N}


lemma pasted_neumann (R : Whorl.Branches M.P v) (hV : OuterPath.Built M V)
    {c : Sample.Path N} (hc : c.base.d ∈ M.P.S) (t : ℝ) (D : Set (E N)) (k : ℕ)
    {h : ℝ} (hh : 0 < h) : Neumann (c.run t).d (pasted R V k (c.run t) D h) := by
  intro x hx n hn
  have hb : bdryDist c.base.d x = 0 := infDist_zero_of_mem hx
  have hg : c.base.d.r₀ + 8*M.r ≤ surfDist c.base.d x + bdryDist c.base.d x :=
    (M.fits _ hc).gap x
  have h₀ : 4*M.r ≤ surfDist c.base.d x := by linarith [c.base.valid.tube.1,M.pos]
  have he : pasted R V k (c.run t) D h =ᶠ[𝓝 x] approx M V k (c.run t) h := by
    filter_upwards [blend_zero M.cut (c.run t).tube h₀] with y hy
    simp only [pasted,Pi.add_apply,Pi.mul_apply,fixedField,blendField,hy,Pi.zero_apply,
      zero_mul,add_zero]
    rfl
  rw [he.fderiv_eq]
  exact hV.normal hc t k hh _ hx _ hn

lemma finite_series (M : Setup N) (hv : Calibrated v) :
    ∃ R : Whorl.Branches M.P v, ∃ V : OuterPath.Sequence N, OuterPath.Built M V ∧
      BoundedSeries (id : Probe M → Probe M) expo (pasted R V) ∧
      ∀ (c : Sample.Path N), c.base.d ∈ M.P.S → ∀ t D k h, 0 < h →
        Neumann (c.run t).d (pasted R V k (c.run t) D h) := by
  obtain ⟨R⟩ := Whorl.branches M.P hv
  obtain ⟨V,hV⟩ := OuterPath.series M
  exact ⟨R,V,hV,global_control id hv R hV,fun _ hc t D k _ hh => pasted_neumann R hV hc t D k hh⟩

end Corner.Lens
