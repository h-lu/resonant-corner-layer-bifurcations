module
public import Resonant.TubeChart.Sector
public import Resonant.Peel.Difference
public import Resonant.FormSpeed.Potential
public import Resonant.FormSpeed.Slide

@[expose] public noncomputable section
namespace Corner.FibreCurve
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Strip Band Shear Asymptotics
variable {N : ℕ} {d : Data N} {D : Set (Corner.E N)} {U : Family N} {Y : Coeff N}
  {v : Normal} {M : Cylinder} {P : ℝ → Corner.E N} {G : Strip.Field}
  {z t h x : ℝ} {p : Plane} {q : Point} {k j i n m : ℕ}

def raw (d : Data N) (U : Family N) (P : ℝ → Corner.E N) (M : Cylinder)
    (h : ℝ) (p : Plane) :=
  Corner.Z d U h (d.atR (P p.2) (h * M.a p.2 * p.1))

def profile (M : Cylinder) (Y : Coeff N) (P : ℝ → Corner.E N) (i : ℕ) (p : Plane) :=
  2 * Y i (P p.2) (M.a p.2 * p.1)

/-- The section lies in the full lifted label. The added potential is h² times
a smooth function of the physical transverse coordinate and the angle. -/
structure Trace (v : Normal) (d : Data N) (D : Set (Corner.E N)) (U : Family N)
    (Y : Coeff N) (M : Cylinder) (P : ℝ → Corner.E N) (G : Strip.Field) : Prop where
  cal : Calibrated v
  geo : Geometry d
  lab : Label d D
  ref : Reference v d D U
  expansion : Corner.Expansion v d D U Y
  model : ModelSmooth M
  plane : M.toroidal = false
  path : ContDiff ℝ ∞ P
  per : Function.Periodic P period
  mem : ∀ x, P x ∈ D
  scale : ∀ x, M.a x = (d.κ (P x))^(-1/3:ℝ)
  first : ∀ z x, M.first z x = Y 1 (P x) (M.a x*z)
  addend : Band.Smooth G
  eqn : ∀ h p, pot M h p = raw d U P M h p + h^2 * G (h*p.1,p.2)

namespace Trace
variable (H : Trace v d D U Y M P G)
include H

lemma frame : Strip.Frame M := Strip.frame H.model

lemma surf (x : ℝ) : P x ∈ d.surface := H.lab.1 (H.mem x)

lemma panel : JetPull.Panel d D (fun p => P p.1) M.a :=
  ⟨H.path.comp contDiff_fst,⟨fun _ => H.per,fun _ _ => rfl⟩,fun _ => H.mem _,
    H.frame.sm,H.frame.per⟩

lemma root (q : Point) : Y 0 (P q.p.2) (stretch M q) = v.lower q.p.1 / M.a q.p.2 ^ 2 := by
  rw [H.expansion.1 _ (H.surf _),Zoom.W_value H.geo H.lab (H.surf _),
    ite_eq_left (H.mem _),stretch,H.scale]
  exact Band.leading (H.geo.positive _ (H.surf _))

lemma reference : (fun q => raw d U P M q.h q.p -
    2*(v.lower q.p.1 / M.a q.p.2 ^ 2)) =O[Band.limit] Band.T := by
  obtain ⟨C,hC,hb⟩ := H.expansion.2.2.2 0 0 0 0
  have he : (fun q => q.h * (1+stretch M q^2)) =O[Band.limit] Band.T :=
    (isBigO_refl Point.h Band.limit).mul (stretched H.frame)
  refine IsBigO.trans ?_ he
  apply IsBigO.of_bound C
  filter_upwards [Band.tend.eventually hb,fit H.frame,Band.pos] with q hh ht hp
  have hi := hh _ (H.surf q.p.2) _ ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0 < q.h * (1+stretch M q^2) by positivity),
    ← mul_assoc,← H.root q]
  simpa only [raw,covNorm,cov,iteratedDeriv_zero,logD,Real.exp_zero,mul_one,
    Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs,Nat.zero_add,pow_one,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+(M.a q.p.2 * q.p.1)^2),jetError,mul_assoc,
    Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,stretch] using hi

lemma tube : Band.Tube v M := by
  apply tube_of_diff H.frame
  have hT : (fun q => q.h ^ 2) =O[Band.limit] Band.T := by
    apply IsBigO.trans _ (Band.he.trans Band.et)
    apply IsBigO.of_bound 1
    filter_upwards [Band.pos,Band.tend.eventually (Ioo_mem_nhdsGT zero_lt_one)] with q hp hq
    rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos (by positivity)]
    exact pow_le_of_le_one hp.le (show q.h < 1 from hq.2).le (by decide)
  have ht := hT.mul H.addend.bounded
  simp only [mul_one] at ht
  apply (ht.add H.reference).congr_left
  intro q
  rw [H.eqn]
  unfold Band.loc
  ring

end Trace

end Corner.FibreCurve
