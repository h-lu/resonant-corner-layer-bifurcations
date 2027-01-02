module
public import Resonant.ShapeTransport.Power

@[expose] public noncomputable section
namespace Corner.ShapeTransport
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeODE (Plane Sector)
open ShapeBox (Hub)
open ShapeAmp (Terms Amp)
open ShapeOrbit (observe)
open ShapeRead (Estimate)
variable {K I : Set ℝ} {U : Terms} {A : Plane → Wave} {p q y : Plane}
  {a b h t x z r s c C ρ ε δ κ η γ D : ℝ} {l m n j i k : ℕ}

theorem bounds (ha : ∀ l, Amp I (U l)) (ho : IsOpen I)
    (hk : IsCompact K) (hi : K ⊆ I) : TransportBounds K (coeff U) := by
  refine ⟨fun l ρ hr t ht =>
    ⟨smul_rapid ((ha l).rapid ⟨hi hr,trivial⟩) _,coeff_regular (ha l) ho (hi hr) ht⟩,?_⟩
  intro R _ l i j k m
  have hs := hk.prod (isCompact_Icc (a := 0) (b := R))
  obtain ⟨C,hC,he⟩ := ShapeRead.compact (D := transport U l) hs
    (fun p hp => transport_at (ha l) ho ⟨hi hp.1,trivial⟩)
    (fun p hp => transport_rapid (ha l) ho ⟨hi hp.1,trivial⟩) i j k m
  refine ⟨C,hC,fun ρ hr t ht => ?_⟩
  have hh := (he (ρ,t) ⟨hr,ht.1.le,ht.2⟩).smul (((t:ℂ)^l)⁻¹)
  rw [rescale,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.1.le,
    mul_comm,← div_eq_mul_inv] at hh
  exact hh.error

end Corner.ShapeTransport
