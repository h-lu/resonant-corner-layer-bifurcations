module
public import Resonant.Surface.Space

@[expose] public noncomputable section
namespace Corner.Surface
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
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}

open scoped ENNReal

lemma singleton (hd : Geometry d) (x : E N) : area N {x} = 0 := by
  have ht : (0:ℝ) < ((N-1:ℕ):ℝ) := by
    have := hd.dim
    exact_mod_cast (by omega : 0 < N-1)
  have := Measure.nullSingletonClass_hausdorff (E N) ht
  rw [area,smul_apply,measure_singleton,smul_zero]

lemma annuli (B : Sheet N) (hne : B.D.Nonempty) :
    ∃ S : ℕ → Set (E N), (∀ n, IsOpen (S n) ∧ 0 < area N (S n ∩ B.D)) ∧
      ∀ i j, i ≠ j → S i ∩ S j = ∅ := by
  obtain ⟨x,hx⟩ := hne
  have step (s : Ioi (0:ℝ)) :
      ∃ t : Ioi (0:ℝ), (t:ℝ) < s ∧ 0 < area N ({y | (t:ℝ) < dist y x ∧ dist y x < s} ∩ B.D) := by
    have ha := pos B.hd B.label hx (ball_mem_nhds x s.property)
    have hs : ¬ ball x s.val ∩ B.D ⊆ {x} :=
      fun he => ha.not_ge ((measure_mono he).trans_eq (singleton B.hd x))
    obtain ⟨y,⟨hy,hd⟩,hn⟩ := not_subset.mp hs
    have hr := half_pos (dist_pos.mpr (show y ≠ x from hn))
    have hu := half_lt_self (dist_pos.mpr (show y ≠ x from hn))
    refine ⟨⟨_,hr⟩,hu.trans (mem_ball.mp hy),pos B.hd B.label hd ?_⟩
    exact inter_mem ((continuous_id.dist continuous_const).continuousAt (lt_mem_nhds hu))
      ((continuous_id.dist continuous_const).continuousAt (gt_mem_nhds (mem_ball.mp hy)))
  choose F hF hG using step
  let R (i : ℕ) := ((F^[i]) ⟨1,one_pos⟩).val
  have hR (i) : R (i+1) = (F ((F^[i]) ⟨1,one_pos⟩)).val := by unfold R; rw [Function.iterate_succ_apply']
  have hr : StrictAnti R := strictAnti_nat_of_succ_lt fun i => (hR i).trans_lt (hF _)
  refine ⟨fun i => {y | R (i+1) < dist y x ∧ dist y x < R i},fun i =>
    ⟨(isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const),?_⟩,fun i j hij => ?_⟩
  · dsimp only
    rw [hR]
    exact hG _
  apply eq_empty_of_forall_notMem
  rintro y ⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩
  rcases lt_or_gt_of_ne hij with h|h
  · exact hi.not_ge (hj'.le.trans (hr.antitone h))
  exact hj.not_ge (hi'.le.trans (hr.antitone h))

lemma infinite_index (B : Sheet N) (hne : B.D.Nonempty) {ι : Type*} (b : HilbertBasis ι ℝ B.L2) : Infinite ι := by
  classical
  have := B.finite
  obtain ⟨S,hs,he⟩ := annuli B hne
  let μ : Measure (E N) := (area N).restrict B.D
  have hm (n) := (hs n).1.measurableSet
  have hf (n) : μ (S n) ≠ ⊤ := measure_ne_top _ _
  let F (n) := indicatorConstLp 2 (hm n) (hf n) (1 : ℝ)
  have hinner (i j) : ⟪F i,F j⟫ = μ.real (S i ∩ S j) := by
    simpa using (L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℝ) (hm i) (hm j)
      (hf i) (hf j))
  have h₁ (i) : F i ≠ 0 := by
    have hp : 0 < μ (S i) := by
      rw [show μ = (area N).restrict B.D from rfl,Measure.restrict_apply (hm i)]
      exact (hs i).2
    have h := hinner i i
    rw [inter_self] at h
    intro hz
    rw [hz,inner_zero_left] at h
    exact (ENNReal.toReal_pos hp.ne' (hf i)).ne h
  have ho : LinearIndependent ℝ F := linearIndependent_of_ne_zero_of_inner_eq_zero h₁
    (fun i j hij => by simp [hinner,he i j hij])
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite ι
  let := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  have := ho.finite
  exact _root_.not_finite ℕ

end Corner.Surface
