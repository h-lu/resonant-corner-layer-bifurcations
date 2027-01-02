module
public import Resonant.SurfacePDE.Energy
public import TauCeti.Analysis.PDE.DirichletProblem

@[expose] public noncomputable section
namespace Corner.SurfacePDE
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TauCeti TauCeti.PDE
open Flatten (Endo asMatrix op_matrix euclid metric near_bounds)
open Elliptic (Mat Form)
open SurfaceSpec (DataSet μ)
open SurfaceLift (bump Chain Couple)
open Locality (band strip strip_compact strip_sub strip_domain band_sub band_open)
variable {T₀ : Collar B.d} {s : DataSet B a V ρ} {u₀ : Space B.hd}
variable (Z : Zone B T₀ χ)
open scoped Distributions

namespace Zone

lemma eqn (hq : Smooth B.D q) {v : Elliptic.W Z.O}
    (ht : ∀ φ : 𝓓(Z.O,ℝ), energyFormH1 (matrix T₀) 0 (mass T₀ q) v
      (W1p.ofTestFunctionₗ volume Z.O 2 φ) = 0) :
    Elliptic.Equation (matrix T₀) (mass T₀ q) v := by
  have h := forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    (Z.bounds hq).integrand 0 v
  have hz (f : Field N) :
      (∫ x in (Z.O : Set (E N)), (0 : Lp ℝ 2 (volume.restrict (Z.O : Set (E N)))) x * f x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Z.O : Set (E N)))] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  simp only [hz] at h
  exact h.mpr ht

lemma test (hu : Represents u₀ (fieldJet u)) (q : Field N) (φ : 𝓓(Z.O,ℝ)) :
    energyFormH1 (matrix T₀) 0 (mass T₀ q) (W1p.restrictL Z.domain u₀)
      (W1p.ofTestFunctionₗ volume Z.O 2 φ) =
       ∫ x in Z.K, density T₀ q u φ x := by
  have hz (x) (hx : x ∉ Z.O) : density T₀ q u φ x = 0 := by
    have hh := notMem_tsupport_iff_eventuallyEq.mp
      (show x ∉ tsupport ⇑φ from fun h => hx (φ.tsupport_subset h))
    have hg : gradient φ x = 0 := by
      apply ext_inner_right ℝ
      intro y
      rw [inner_gradient_left,hh.fderiv_eq,inner_zero_left]
      simp
    simp [density,hg,hh.eq_of_nhds]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Z.K) (fun x hx => hz x (fun h => hx (Z.sub h))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,energyFormH1_def]
  have ha : (Z.O : Set (E N)) ⊆ B.d.Ω := Z.domain
  have hv := (W1p.value_restrictL_ae Z.domain u₀).trans
    (ae_restrict_of_ae_restrict_of_subset ha hu.1)
  have hg := (W1p.gradient_restrictL_ae Z.domain u₀).trans
    (ae_restrict_of_ae_restrict_of_subset ha hu.2)
  apply integral_congr_ae
  filter_upwards [hv,hg,W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ,
    gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hv hg hv' hg'
  rw [W1p.value_ofTestFunctionₗ] at hv'
  simp [hv,hg,hv',hg',matrix,op_matrix,density,fieldJet]

end Zone

end Corner.SurfacePDE
