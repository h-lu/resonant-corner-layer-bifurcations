module
public import Resonant.ShapeOrbit.Travel

@[expose] public noncomputable section
namespace Corner.ShapeOrbit
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeODE (Plane Profile Sector Growing joint)
open ShapePulse (Light Pulse)
open ShapeAmp
open Orbit (Param action)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p : Plane}
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.Block v P}
  {A E : Plane → Wave} {α β : ℂ} {f g w u : Wave} {d : Plane → ℂ}

def bundle (F : Profile) (r : Coords) (p : Plane) := factor p.1 r * travel F p r

lemma uniform (hf : Pulse univ F) : Orbit.Uniform (bundle F) := by
  constructor
  · have h₁ : ContDiff ℝ ∞ (fun t : Coords × Plane => ((1+t.2.1^2:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.add ((contDiff_fst.comp contDiff_snd).pow 2))
    exact (h₁.mul (Orbit.phase_smooth.comp (by fun_prop :
      ContDiff ℝ ∞ (fun t : Coords × Plane => t.2.1*t.1.2)))).mul
      (Complex.ofRealCLM.contDiff.comp ((smooth hf).comp
        ((contDiff_fst.comp contDiff_fst).add (contDiff_const.prodMk contDiff_snd))))
  intro n u
  let R := |u.1.1|+|u.1.2.1|+1
  have hr : 0 ≤ R := by unfold R; positivity
  choose C hc hC using trav_bound hf hr
  let B (i : ℕ) := (n.choose i:ℝ) * ‖ContinuousLinearMap.snd ℝ ShapeODE.Point ℝ‖^i *
    C (n-i) (i+2)
  refine ⟨∑ i ∈ Finset.range (n+1), B i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hc _ _)),?_⟩
  have ha : Continuous (fun r : Coords => |r.1.1|+|r.1.2.1|) := by fun_prop
  filter_upwards [ha.continuousAt.eventually (gt_mem_nhds
    (show |u.1.1|+|u.1.2.1| < R by unfold R; linarith))] with r h
  have hh : |r.1.1| ≤ R ∧ |r.1.2.1| ≤ R := by
    constructor <;> linarith [abs_nonneg r.1.1,abs_nonneg r.1.2.1]
  intro p
  refine (norm_iteratedFDeriv_mul_le (factor_smooth p.1) (travel_smooth hf p) r (n := n)
    (by simp)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fac_bound p.1 i r)
    (Nat.cast_nonneg (α := ℝ) (n.choose i))) (norm_nonneg _)).trans ?_
  rw [← mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _ _ r hh.1 hh.2 p) (by positivity)

def sample (F : Profile) (r : Coords) :=
  action (r.1.2,r.2) (rep (field F (r.1.1,0)))

lemma sample_eq (hf : Pulse univ F) (r : Coords) :
    sample F r = Orbit.actL ((uniform hf).bcf r) (rep Orbit.envelope) := by
  have hp : rapidWave (field F (r.1.1,0)) := (hf.slice (ρ := r.1.1) trivial).rapid
  rw [sample,Orbit.bundle_action hp]
  congr 2
  ext p
  simp only [Orbit.Uniform.eval,Orbit.bundle,Orbit.fac,Orbit.trav,bundle,travel,factor,
    ShapeODE.joint,Function.uncurry,Prod.fst_add,Prod.snd_add,add_zero]
  rfl

lemma sample_smooth (hf : Pulse univ F) : ContDiff ℝ ∞ (sample F) := by
  rw [funext (sample_eq hf)]
  exact (((ContinuousLinearMap.apply ℂ H (rep Orbit.envelope)).comp Orbit.actL).restrictScalars ℝ
    ).contDiff.comp (uniform hf).contDiff

end Corner.ShapeOrbit
