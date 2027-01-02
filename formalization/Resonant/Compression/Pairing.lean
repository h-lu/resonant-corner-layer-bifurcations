module
public import Resonant.Compression.Lift
public import Resonant.Nonlinear.Weak

@[expose] public noncomputable section
namespace Corner.Compression
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
variable {k : E N → Line}
open Nonlinear
lemma pair_lift (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hf : ClassicalField d (lift T D k f)) (hψ : ContinuousOn ψ d.closed) :
    Pairing d (lift T D k f) ψ =
      ∫ y in D, f y * (∫ t in window d, jac d y t * k y t * ψ (d.atR y t)) ∂area N := by
  have hK := Locality.label_compact hd hD
  have hm : d.tube D (window d) ⊆ d.closed := (inside hd hD).trans subset_closure
  have hc : ContinuousOn (fun x => lift T D k f x * ψ x) (d.tube D (window d)) :=
    ((classical_cont hf).mul hψ).mono hm
  rw [Pairing,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hd.isOpen.measurableSet
    (inside hd hD) (fun x hx => by rw [lift_out T hx.2,zero_mul]),
    Tube.integral (I := window d) hd T hK hD.1 isCompact_Icc (fun _ ht => short T ht) hc]
  apply setIntegral_congr_fun hK.measurableSet
  intro y hy
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [lift_at T hD hy ht]
  ring

lemma adjoint (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hf : ∀ y ∈ D, ContDiffAt ℝ 2 f y)
    (hψ : ContinuousOn ψ d.closed) :
    Pairing d (lift T D (atom v d χ h) f) ψ =
      surfacePair D f (compressed v d χ h ψ) := by
  rw [pair_lift hd T hD (lift_classical hv hd T hD hc hh hf) hψ,surfacePair]
  exact setIntegral_congr_fun (Locality.label_compact hd hD).measurableSet fun _ hy =>
    congrArg (f _ * ·) (extract hv hd hc hh (hD.1 hy) ψ)

lemma read_lift (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (f : Field N) (hy : y ∈ D) :
    compressed v d χ h (lift T D (atom v d χ h) f) y = f y := by
  rw [← extract hv hd hc hh (hD.1 hy)]
  have he := congrArg (· * f y) (unit hv hd hc hh (hD.1 hy))
  rw [one_mul,← integral_mul_const] at he
  refine Eq.trans ?_ he
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [lift_at T hD hy ht]
  ring

lemma isometry (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hf : ∀ y ∈ D, ContDiffAt ℝ 2 f y)
    (hg : ∀ y ∈ D, ContDiffAt ℝ 2 g y) :
    Pairing d (lift T D (atom v d χ h) f) (lift T D (atom v d χ h) g) =
      surfacePair D f g := by
  rw [adjoint hv hd T hD hc hh hf (classical_cont (lift_classical hv hd T hD hc hh hg))]
  exact setIntegral_congr_fun (Locality.label_compact hd hD).measurableSet fun _ hy =>
    congrArg (f _ * ·) (read_lift hv hd T hD hc hh g hy)


end Corner.Compression
