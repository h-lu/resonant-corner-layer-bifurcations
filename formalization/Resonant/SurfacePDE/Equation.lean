module
public import Resonant.SurfacePDE.Test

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

def shifted (a l : ℝ) (V ρ : Field N) : Field N := fun x => (V x - l * ρ x) / a

lemma shift_reg (s : DataSet B a V ρ) (l : ℝ) : Smooth B.D (shifted a l V ρ) :=
  fun _ hx => ((s.pot _ hx).sub (contDiffAt_const.mul (s.reg _ hx))).div_const _

lemma convert_residual (s : DataSet B a V ρ) (hξ : B.Reads ξ f) (hζ : B.Reads ζ g) (l : ℝ) :
    a * residual B (shifted a l V ρ) f g = s.Q ξ ζ - l * ⟪s.K ξ,s.K ζ⟫ := by
  have h₁ := Surface.integral B.hd B.label ((s.hV.mul hξ.1.cont).mul hζ.1.cont)
  have h₂ := Surface.integral B.hd B.label ((s.hw.mul hξ.1.cont).mul hζ.1.cont)
  rw [residual,s.integral hξ hζ,s.mass (ξ := ξ) (ζ := ζ) hξ.2.1 hζ.2.1,
    form,Surface.energy_comm B.d B.D g,mul_add,add_sub_assoc,surfacePair,
    surfacePair,surfacePair,← integral_const_mul,← integral_const_mul]
  congr 1
  refine Eq.trans ?_ (integral_sub h₁ (h₂.const_mul l))
  apply integral_congr_ae
  filter_upwards with x
  have := s.pos.ne'
  simp only [Pi.mul_apply,shifted]
  field_simp

namespace Zone
lemma energy (hq : Smooth B.D q) (hc : Couple B T₀ χ ξ u₀ f) (φ : 𝓓(Z.O,ℝ)) :
    energyFormH1 (matrix T₀) 0 (mass T₀ q) (W1p.restrictL Z.domain u₀)
      (W1p.ofTestFunctionₗ volume Z.O 2 φ) = residual B q f (average B.d Z.r φ) := by
  rw [Z.test hc.2,Z.integrate hq hc.1.1 (φ.contDiff.of_le (by simp))]

lemma equation (h : Chain B T₀ χ ξ u₀) (he : s.Eigen l ξ) :
    Elliptic.Equation (matrix T₀) (mass T₀ (shifted a l V ρ)) (W1p.restrictL Z.domain u₀) := by
  have hq := shift_reg s l
  apply Z.eqn hq
  intro φ
  obtain ⟨ζ,hζ⟩ := B.read (avg_c2 B.hd B.label (φ.contDiff.of_le (by simp)) Z.r)
  let A := energyFormH1L (Z.bounds hq).integrand
  let v := W1p.ofTestFunctionₗ volume Z.O 2 φ
  have hh (i) : a * A (W1p.restrictL Z.domain (h.lifted i)) v =
      s.Q (h.state i) ζ - l * ⟪s.K (h.state i),s.K ζ⟫ := by
    unfold A
    rw [energyFormH1L_apply]
    exact (congrArg (a * ·) (Z.energy hq (h.read i) φ)).trans
      (convert_residual s (h.read i).1 hζ l)
  have hv := (((A.flip v).continuous.comp (W1p.restrictL Z.domain).continuous).tendsto
    u₀).comp h.target
  have hr := (((s.Q.flip ζ).continuous.tendsto ξ).comp h.origin).sub
    ((((s.K.continuous.tendsto ξ).comp h.origin).inner (tendsto_const_nhds (x := s.K ζ))).const_mul l)
  have hh' := tendsto_nhds_unique_of_eventuallyEq (hv.const_mul a) hr
    (Eventually.of_forall hh)
  change a * A (W1p.restrictL Z.domain u₀) v = s.Q ξ ζ - l * ⟪s.K ξ,s.K ζ⟫ at hh'
  rw [he,sub_self] at hh'
  exact (energyFormH1L_apply (Z.bounds hq).integrand _ _).symm.trans
    ((mul_eq_zero.mp hh').resolve_left s.pos.ne')

end Zone

end Corner.SurfacePDE
