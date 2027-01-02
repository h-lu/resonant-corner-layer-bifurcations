module
public import Resonant.Smooth.Hessian

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


def TangentH (e : E N) (x : E N) (f : Field N) : Prop :=
  ∀ v, height e v = 0 → ∀ w, Half x (fun y => fderiv ℝ (D f v) y w)

lemma diag_half (he : ‖e‖ = 1) (ht : TangentH e x f) {b : E N → E N}
    (hb : ContDiffAt ℝ 1 b x) : Half x (fun y => diagonal e f y (b y)) := by
  have h {w : E N → E N} (hw : ContDiffAt ℝ 1 w x) :
      Half x (fun y => tangEntry e f y (b y) (w y)) := by
    refine Half.sum (g := fun i y => b y i *
      fderiv ℝ (D f (proj e (standard i))) y (w y)) fun i _ => ?_
    exact (Half.of_c1 ((EuclideanSpace.proj i : E N →L[ℝ] ℝ).contDiff.contDiffAt.comp x hb)).mul
      (half_apply (ht _ (height_proj he _)) hw)
  exact (h hb).add ((Half.of_c1 ((height e).contDiff.contDiffAt.comp x hb)).mul
    (h (w := fun _ => e) contDiffAt_const))

lemma rest_half (c : Flatten.Chart Ω e r F Φ) (hx : x ∈ ball 0 r)
    (hf : ContDiffAt ℝ 2 f x) (ht : TangentH e x f) :
    Half x (rest e f F Φ) ∧ Half x (fun y => factor e (fderiv ℝ F (Φ y))) := by
  have h₁ := (c.forward _ (ball_subset_closedBall hx)).fderiv_right
    (by decide : (2:ℕ∞ω)+1 ≤ 3)
  have h₂ := h₁.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)
  have h₃ : ContDiffAt ℝ 1 Φ x := (c.reverse _ (ball_subset_closedBall hx)).of_le (by decide)
  have hv (i : Fin N) : ContDiffAt ℝ 1 (fun y => fderiv ℝ F (Φ y) (standard i)) x :=
    ((h₁.of_le (by decide)).comp x h₃).clm_apply contDiffAt_const
  constructor
  · unfold rest
    apply Half.sum
    intro i _
    exact (diag_half c.unit ht (hv i)).add (Half.of_c1
      ((hf.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).clm_apply
        (((h₂.comp x h₃).clm_apply contDiffAt_const).clm_apply contDiffAt_const)))
  · unfold factor
    apply Half.sum
    intro i _
    exact Half.of_c1 (((height e).contDiff.contDiffAt.comp x (hv i)).pow _)

lemma reflected_c2h {w : W (B N r)}
    (c : Flatten.Chart Ω e r F Φ) (ho : IsOpen Ω)
    (hv : ∀ x ∈ ball 0 r, Half x (V ∘ Φ))
    (hc : ContDiffOn ℝ 2 g Ω) (hp : ∀ y ∈ Ω, Lap g y = V y * g y)
    (hw : Twice w) (hg : LocHalf (B N r) (preciseGrad w)) (ht : TangentC1 e r (precise w))
    (hk : ∀ x ∈ ball 0 r, TangentH e x (precise w))
    (hf : IsEvenOn e r (precise w)) (he : EqOn (precise w) (g ∘ Φ) (upper e r : Set (E N)))
    (hx : x ∈ ball 0 r) : C2H x (precise w) := by
  have hV : ContinuousOn (V ∘ Φ) (ball 0 r) :=
    fun y hy => (hv y hy).continuous.continuousWithinAt
  have h := c.reflected_classical ho hV hc hp hw hg ht hf he
  have ha (y) (hy : y ∈ ball 0 r) := h.contDiffAt (isOpen_ball.mem_nhds hy)
  let H := missing e (precise w) V F Φ
  have hH (y) (hy : y ∈ ball 0 r) : Half y H := by
    obtain ⟨hr,hd⟩ := rest_half c hy (ha y hy) (hk y hy)
    exact (((hv y hy).mul (Half.of_c1 ((ha y hy).of_le (by decide)))).sub hr).div hd
      (factor_pos c.unit (c.d_surj hy)).ne'
  have hev (y) (hy : y ∈ ball 0 r) : Half y (evenVal e H) :=
    (hH _ (fold_ball e hy)).comp_lip (isOpen_ball.mem_nhds hy) (fold_lip c.unit r)
  have hu := c.upper_classical hc he
  have hm := c.missing_eq hu (c.upper_pde ho hp he)
  have heq : EqOn (fun y => Hess (precise w) y e e) (evenVal e H) (ball 0 r) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_ball _
      (fun y hy => (hev y hy).continuous.continuousWithinAt)
    · rw [Measure.restrict_congr_set (off_ae c.unit r)]
      filter_upwards [ae_restrict_mem (off e r).isOpen.measurableSet] with y hy
      exact (off_data c.unit hf hu hm hy).2
    · intro y hy
      have h₁ := (ha y hy).fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)
      have h₂ := (h₁.fderiv_right (by decide : (0:ℕ∞ω)+1 ≤ 1)).continuousAt
      exact ((h₂.clm_apply continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
  refine .of_diag (ha x hx) fun v => ?_
  refine ((diag_half c.unit (hk x hx) (b := fun _ => v) contDiffAt_const).add
    ((Half.const ((height e v)^2)).mul (hev x hx))).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [diagonal_eq e (ha y hy),show Hess (precise w) y e e = _ from heq hy]

end Corner.Up

