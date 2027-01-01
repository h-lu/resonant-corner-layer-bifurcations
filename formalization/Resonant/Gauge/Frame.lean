module
public import Resonant.Gauge.Panel
public import Resonant.PulseEntry.Coeff

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {N : ℕ} {d : Data N} {x y : E N} {f₀ : ℝ → Field N}
  {P : Pool N} {v : Normal} {R : Whorl.Branches P v}
  {d₀ : ι → Data N} {u : ι → E N} {B : ι → Field N}
  {b : ι → Spot P} {c : Sample.Path N} {D : Set (E N)}


lemma Weighted.apply [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
    {A : ι → X → Y →L[ℝ] Z} (h : Weighted w a A) (hf : Tame a F) :
    Weighted w a (fun i x => A i x (F i x)) := by
  refine Weighted.restore h.pos ?_
  exact (h.normed.pair hf).post (g := fun z : (Y →L[ℝ] Z) × Y => z.1 z.2)
    (contDiff_fst.clm_apply contDiff_snd)

lemma Weighted.factor {F H : ι → X → ℝ} (h : Weighted w a F) (hh : Tame a H) :
    Weighted w a (H*F) := ((Weighted.unit hh).mul h).change fun _ => one_mul _

lemma project_tame (hn : Tame u (fun i => (d₀ i).normal)) (e : E N) :
    Tame u (fun i y => project (d₀ i) y e) :=
  hn.post (g := fun z : E N => e - (inner ℝ z e) • z)
    (contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id))

lemma wt_tame (hn : Tame u (fun i => (d₀ i).normal)) (e : Fin k → E N) (J : Fin k → Fin N) :
    Tame u (fun i => wt (d₀ i) e J) := by
  let A (j : Fin k) (z : E N) := (e j - (inner ℝ z (e j)) • z) (J j)
  have ha (j) : ContDiff ℝ ∞ (A j) :=
    (EuclideanSpace.proj (J j)).contDiff.comp
      (contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id))
  exact hn.post (g := fun z => ∏ j, A j z) (contDiff_prod (f := A) fun _ _ => ha _)

lemma frame_weight (hn : Tame u (fun i => (d₀ i).normal)) (h : Weighted w u B)
    (e : Fin k → E N) :
    Weighted w u (fun i y => NormalODE.frame (d₀ i) (B i) k y e) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    let A := fun (I : Fin k → Fin N) i y =>
      NormalODE.frame (d₀ i) (B i) k y (fun j => NormalODE.axis (I j))
    let C := fun I i y => wt (d₀ i) (fun j : Fin k => e j.succ) I y *
      fderiv ℝ (A I i) y (project (d₀ i) y (e 0))
    have hc (I) : Weighted w u (C I) :=
      ((ih (fun j => NormalODE.axis (I j))).diff.apply (project_tame hn (e 0))).factor
        (wt_tame hn _ _)
    refine (Weighted.sum (I := Finset.univ) h.pos (fun I _ => hc I)).congr
      fun i => .of_forall fun y => ?_
    exact frame_succ _ _ _ _

lemma cov_weight (hn : Tame u (fun i => (d₀ i).normal)) (h : Weighted w u B)
    (k : ℕ) : ∃ C > 0, ∀ i, covNorm (d₀ i) (B i) k (u i) ≤ C*w i := by
  choose C _ hc using fun I : Fin k → Fin N =>
    (frame_weight hn h (fun j => NormalODE.axis (I j))).value
  let r := ∑ I, C I ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt r + 1,by positivity,fun i => ?_⟩
  have hw := h.pos i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw.le)
  rw [covNorm,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hr]
  unfold r
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← mul_pow,frame_cov _ ((hn.smooth i).of_le (by simp)) ((h.smooth i).of_le (by simp))]
  exact sq_le_sq.mpr ((show |_| ≤ C I*w i from (Real.norm_eq_abs _).symm.trans_le (hc I i)).trans
    (le_abs_self _))


end Corner.Gauge
