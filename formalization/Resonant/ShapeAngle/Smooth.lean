module
public import Resonant.ShapeAngle.Coordinate
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

@[expose] public noncomputable section
namespace Corner.ShapeAngle
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G : ℝ → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma integral (ho : IsOpen K) (hf : SmoothPeriodic K F) (hr : ρ ∈ K) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ∫ x in (0:ℝ)..p.2, F p.1 x) (ρ,t) := by
  let U := K ×ˢ (univ : Set ℝ)
  let H : (ℝ × ℝ) × ℝ → ℝ := fun p => F p.1.1 (p.1.2 * p.2)
  have hu : IsOpen U := ho.prod isOpen_univ
  have hh : ContDiffOn ℝ ∞ H (U ×ˢ univ) := by
    intro p hp
    exact (((hf p.1.1 hp.1.1).2 (p.1.2*p.2)).comp
      (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.1.2*q.2)) p
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.mul contDiffAt_snd))).contDiffWithinAt
  have hs := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := ⊤) (U := U)
    RefBuild.unit_integrable continuous_subtype_val (hu.prod isOpen_univ) hh
    (fun _ hp _ => ⟨hp,mem_univ _⟩)
  have hx := contDiffAt_snd.smul (hs.contDiffAt
    (hu.mem_nhds (show (ρ,t) ∈ U from ⟨hr,mem_univ _⟩)))
  apply hx.congr_of_eventuallyEq
  filter_upwards with p
  simp only [H,one_smul,RefBuild.unitI]
  change _ = p.2 • ∫ y : Icc (0:ℝ) 1, F p.1 (p.2*y)
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (F p.1) p.2
  rw [mul_zero,mul_one] at he
  simpa only [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc] using he.symm

lemma joint (hf : TorusFamily P) (hr : ρ ∈ P.I) (t : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (angle P)) (ρ,t) :=
  contDiffAt_fst.mul (integral hf.1 (smooth hf) hr t)

end Corner.ShapeAngle
