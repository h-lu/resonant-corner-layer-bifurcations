module
public import Resonant.Scalar.Scale
public import Resonant.Germ.Rescale

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : ℝ} {M b : Y → ℝ}
    {T : Y → A →L[ℝ] A} {v e : Y → A} {l : Y → A →L[ℝ] ℝ} {x : Y} {n : ℕ∞ω}

omit [CompleteSpace A] in
lemma scaled_reg (hd : 0 < d) (hp : 0 < M x) (hm : ContDiffAt ℝ n M x)
    (hb : ContDiffAt ℝ n b x) (ht : ContDiffAt ℝ n T x) (hv : ContDiffAt ℝ n v x)
    (he : ContDiffAt ℝ n e x) (hl : ContDiffAt ℝ n l x) :
    ContDiffAt ℝ n (fun i => scaled d (M i) (b i) (T i) (v i) (e i) (l i)) x := by
  have ha : ContDiffAt ℝ n (fun i => base d (M i) (T i) (v i) (l i)) x :=
    (contDiffAt_const.prodMk (contDiffAt_const.mul hm)).prodMk
      ((((contDiffAt_const (c := d)).smul ht).prodMk ((contDiffAt_const (c := d)).smul hv)).prodMk
        (((contDiffAt_const (c := d)).div hm hp.ne').smul hl))
  have hr : ContDiffAt ℝ n (fun i => forcing d (M i) (T i) (e i) (l i)) x :=
    ((contDiffAt_const (c := -(d^7)⁻¹)).smul (ht.clm_apply he)).prodMk
      ((hl.clm_apply he).div (hm.mul contDiffAt_const) (mul_pos hp (pow_pos hd 10)).ne')
  exact (ha.prodMk hr).prodMk (hb.div (hm.mul contDiffAt_const) (mul_pos hp (pow_pos hd 5)).ne')

section
variable {p : Y → Param A} {q s : Y → ℝ} {a : ℝ}
lemma out_reg (hz : ContDiffAt ℝ ω (form A).Y (p x,q x/a))
    (hp : ContDiffAt ℝ n p x) (hs : ContDiffAt ℝ n s x) (hq : ContDiffAt ℝ n q x) :
    ContDiffAt ℝ n (fun i => (form A).out (p i) a (s i) (q i)) x :=
  hs.mul ((hz.of_le le_top).comp (f := fun i => (p i,q i/a)) x (hp.prodMk (hq.div_const a)))

lemma back_reg (hz : ContDiffAt ℝ ω (form A).X (p x,q x/s x))
    (hp : ContDiffAt ℝ n p x) (hs : ContDiffAt ℝ n s x) (hs' : 0 < s x)
    (hq : ContDiffAt ℝ n q x) :
    ContDiffAt ℝ n (fun i => (form A).back (p i) a (s i) (q i)) x :=
  contDiffAt_const.mul ((hz.of_le le_top).comp (f := fun i => (p i,q i/s i)) x
    (hp.prodMk (hq.div hs hs'.ne')))
end

end Corner.ScalarModel
