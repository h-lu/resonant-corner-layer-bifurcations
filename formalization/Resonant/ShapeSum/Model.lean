module
public import Resonant.ShapeSum.Inner

@[expose] public noncomputable section
namespace Corner.ShapeSum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut
variable {h₀ : Chosen P K S θ α}

lemma first (hs : Profiles v P S) (hf : TorusFamily P) (hr : ρ ∈ P.I)
    (θ : Line) (α : ℕ → ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (model P S θ α ρ).first) ∧
    (∀ z, Function.Periodic ((model P S θ α ρ).first z) period) ∧
    ∃ C > 0, ∀ z x, |(model P S θ α ρ).first z x| ≤ C*(1+z^2) := by
  have hg : Growing P.I (2:ℕ) (ShapeCut.rad P (S 1)) := growth hf (hs.data 1)
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_,fun z => (hg.smooth_at z ρ hr).1,?_⟩
  · exact (hg.reorder hr p.2 p.1).comp (f := fun p : Plane => (ρ,p)) p
      (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨C,hC,hb⟩ := hg.value (singleton_subset_iff.mpr hr) isCompact_singleton
  refine ⟨C*2,by positivity,fun z x => (hb ρ (mem_singleton ρ) z x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs z,sq_nonneg (1-|z|)]) hC.le

lemma smooth (h₀ : Chosen P K S θ α) (hs : Profiles v P S) (hf : TorusFamily P)
    (hr : ρ ∈ P.I) : ModelSmooth (model P S θ α ρ) := by
  have hg := frame hf hr
  obtain ⟨h₁,h₂,h₃⟩ := first hs hf hr θ α
  refine ⟨hg.rho,Curve.period_pos,?_,hg.sm,hg.per,fun x => ⟨hg.pos x,hg.speed x⟩,
    h₁,h₂,h₃,Curve.gate_spec.1,Curve.gate_spec.2.1,Curve.gate_spec.2.2,?_⟩
  · intro g h
    rcases h with rfl|h
    · exact ⟨hg.ga,hg.gp⟩
    rw [mem_singleton_iff] at h
    subst g
    exact ⟨hg.ns,hg.np⟩
  filter_upwards [self_mem_nhdsWithin] with h hh z _
  refine ⟨periodic hs hf hr θ α h z,fun x => ?_⟩
  exact (joint_raw h₀ hs hf hr hh z x).comp
    (f := fun p : ℝ × ℝ × ℝ => (ρ,p)) (h,z,x) (contDiffAt_const.prodMk contDiffAt_id)

structure Prepared (v : Normal) (P : Revolution) (K : Set ℝ) (Y : ℝ → Cylinder) : Prop where
  sum : InnerSum v P K Y
  smooth : ∀ ρ ∈ K, ModelSmooth (Y ρ)
  torus : ∀ ρ, (Y ρ).toroidal = true
  shape : ∀ ρ, (Y ρ).ρ = ρ
  radius : ∀ ρ x, (Y ρ).a x = (Y ρ).γ x 0
  reparam : ∀ ρ ∈ K, ∃ y : Line, ContDiff ℝ ∞ y ∧
    (∀ x, 0 < deriv y x ∧ y (x+period) = y x + period) ∧
    (Y ρ).γ = P.γ ρ ∘ y ∧ (Y ρ).n = P.normal ρ ∘ y

theorem prepare (hv : Calibrated v) (hf : TorusFamily P) (hk : K ⊆ P.I)
    (hc : IsCompact K) : ∃ Y, Prepared v P K Y := by
  obtain ⟨S,hs⟩ := profiles hv hf
  obtain ⟨θ,α,h₀⟩ := ShapeCut.choose hs hf hk hc
  refine ⟨model P S θ α,summed h₀ hs hf hk hc,fun _ hr => smooth h₀ hs hf (hk hr),
    fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun ρ hr => ?_⟩
  obtain ⟨hy,hy'⟩ := reparametrize hf (hk hr)
  exact ⟨inverse P ρ,hy,hy',rfl,rfl⟩

end Corner.ShapeSum
