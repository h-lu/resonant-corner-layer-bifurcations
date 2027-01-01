module
public import Resonant.Envelope.Correct
public import Resonant.Band.Plane

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


def slice (F : Strip.Field) (p : Plane) := fderiv ℝ F p (1,0)
def mean (F : Strip.Field) (p : Plane) := ∫ s in (0:ℝ)..1, F (s*p.1,p.2)
def core (F : Strip.Field) : Line := fun x => F (0,x)

lemma core_reg (hf : Band.Smooth F) : Envelope.Smooth (core F) :=
  ⟨contDiff_iff_contDiffAt.mpr fun x => (hf.at_zero x).comp (f := fun t => (0,t)) x
    (contDiffAt_const.prodMk contDiffAt_id),hf.per 0⟩

lemma tubes (hf : Band.Smooth F) :
    ∃ b > 0, ∀ t, |t| < b → ∀ x, ContDiffAt ℝ ∞ F (t,x) := by
  obtain ⟨b,hb,he⟩ := Metric.mem_nhds_iff.mp hf.reg
  exact ⟨b,hb,fun t ht => he (by simpa [mem_ball,Real.dist_eq] using ht)⟩

lemma compressed (ht : |t| < b) (hs : s ∈ Icc (0:ℝ) 1) : |s*t| < b := by
  rw [abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt ht

lemma mean_smooth (hf : Band.Smooth F) : Band.Smooth (mean F) := by
  constructor
  · intro t x
    simp only [mean,fun y => hf.per y x]
  obtain ⟨b,hb,he⟩ := tubes hf
  let A := {p : Plane | |p.1| < b}
  let B := {y : Plane × ℝ | |y.2*y.1.1| < b}
  let H : Plane × ℝ → Line := fun y _ => F (y.2*y.1.1,y.1.2)
  have hA : IsOpen A := isOpen_lt continuous_fst.abs continuous_const
  have hB : IsOpen B := isOpen_lt (continuous_snd.mul continuous_fst.fst).abs continuous_const
  have hH : NormalODE.Reg B H := fun y hy _ =>
    (he _ hy _).comp (f := fun w : (Plane × ℝ) × ℝ => (w.1.2*w.1.1.1,w.1.1.2)) _
      ((contDiffAt_fst.snd.mul contDiffAt_fst.fst.fst).prodMk contDiffAt_fst.fst.snd)
  have hu := RefBuild.avg_reg hH hB hA (fun _ h => compressed h.1 h.2)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hb] with t ht x
  have hx : (t,x) ∈ A := by simpa [A,mem_ball,Real.dist_eq] using ht
  have hh := hu.at_s hx 0
  simpa only [RefBuild.avg_val,H] using! hh


end Corner.Shear
