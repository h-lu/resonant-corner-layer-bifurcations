module
public import Resonant.ShapePulse.Projection

@[expose] public noncomputable section
namespace Corner.ShapePulse
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open NormalODE ShapeODE
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ σ D : ℝ} {l k m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {f g : Line} {X Y : ℝ → Line} {m₀ m₁ : ℤ}

lemma neighborhood (hp : z ∈ K) {u w : Point} (hz : u.1 = z) (hw : w ∈ closedBall u δ) :
    w.1 ∈ cthickening δ K :=
  mem_cthickening_of_dist_le _ u.1 δ _ (hz ▸ hp) ((le_max_left _ _).trans hw)

lemma Fast.ball (hf : Fast I F) (hk : cthickening δ K ⊆ I) (hc : IsCompact K)
    (hb : 0 < b) : ∃ D > 0, ∀ p : Point, p.1 ∈ K → ∀ q ∈ closedBall p δ,
      ‖joint F q‖ ≤ (D * Real.exp (-(b*|p.2.1|)))^2 := by
  obtain ⟨C,hC,h⟩ := hf _ hk hc.cthickening (2*b) (by positivity)
  refine ⟨Real.sqrt (C * Real.exp (2*b*δ)),by positivity,fun p hp q hq => ?_⟩
  have he : |p.2.1| - |q.2.1| ≤ δ := by
    have hd : dist q.2.1 p.2.1 ≤ δ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (mem_closedBall.mp hq))
    rw [dist_comm,Real.dist_eq] at hd
    exact (abs_sub_abs_le_abs_sub _ _).trans hd
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  exact (h _ (neighborhood hp rfl hq) q.2.2 q.2.1).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by push_cast; nlinarith [mul_le_mul_of_nonneg_left he hb.le])) hC.le)

lemma Light.gradient (hf : Light I F) (ho : IsOpen I) (hk : K ⊆ I) (hc : IsCompact K)
    (hb : 0 < b) : ∃ C > 0, ∀ p : Point, p.1 ∈ K →
      ‖fderiv ℝ (joint F) p‖ ≤ C * Real.exp (-(b*|p.2.1|)) := by
  obtain ⟨δ,hd,hi⟩ := hc.exists_cthickening_subset_open ho hk
  obtain ⟨D,hD,h⟩ := hf.fast.ball hi hc hb
  obtain ⟨A,hA,ha⟩ := hf.toPulse.estimate ho hk hc 1 0
  obtain ⟨B,hB,hc⟩ := hf.toPulse.estimate ho hi hc.cthickening 2 0
  refine ⟨(2+B+A/δ)*D,by positivity,fun p hp => ?_⟩
  rw [mul_assoc]
  rcases le_total (D * Real.exp (-(b*|p.2.1|))) δ with ht|ht
  · refine (JetPull.gradient_bound hd (by positivity) ht ?_ (h p hp) ?_).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ A/δ)) (by positivity))
    · intro q hq
      exact (hf.sym 0).reorder (hi (neighborhood hp rfl hq)) _ _
    intro q hq
    rw [JetPull.second,← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    simpa only [pow_zero,one_mul] using hc q.1 (neighborhood hp rfl hq) q.2.1 q.2.2
  have hv : ‖fderiv ℝ (joint F) p‖ ≤ A := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_one] using ha _ hp p.2.1 p.2.2
  refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2+B+A/δ)))
  rw [add_mul,div_mul_cancel₀ _ hd.ne']
  exact le_add_of_nonneg_left (by positivity)

lemma Light.slot {G : Profile} {e : Point} (hf : Light I F) (ho : IsOpen I) (hp : Pulse I G)
    (he : ‖e‖ = 1)
    (hd : ∀ ρ ∈ I, ∀ x z, fderiv ℝ (joint F) (ρ,z,x) e = G (ρ,x) z) : Light I G := by
  refine ⟨hp,fun K hk hc b hb => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.gradient ho hk hc hb
  refine ⟨C,hC,fun ρ hr x z => ?_⟩
  rw [← hd ρ (hk hr) x z,← Real.norm_eq_abs]
  exact ((fderiv ℝ (joint F) (ρ,z,x)).le_opNorm e).trans (by rw [he,mul_one]; exact h _ hr)

lemma Light.shape (hf : Light I F) (ho : IsOpen I) : Light I (ShapeODE.shape F) := by
  refine hf.slot (e := (1,0,0)) ho (hf.toPulse.direction ho (1,0)) (by simp [Prod.norm_def]) ?_
  intro ρ hr x z
  rw [ShapeODE.split (hf.sym 0) hr x z]
  simp [one,two,three,includeSlot,joint]

lemma Light.angle (hf : Light I F) (ho : IsOpen I) : Light I (tangent F) := by
  refine hf.slot (e := (0,0,1)) ho (hf.toPulse.direction ho (0,1)) (by simp [Prod.norm_def]) ?_
  intro ρ hr x z
  rw [ShapeODE.split (hf.sym 0) hr x z]
  simp [one,two,three,includeSlot,joint]

lemma Light.normal (hf : Light I F) (ho : IsOpen I) : Light I (rd F 1) := by
  refine hf.slot (e := (0,1,0)) ho (hf.toPulse.deriv 1) (by simp [Prod.norm_def]) ?_
  intro ρ hr x z
  rw [ShapeODE.split (hf.sym 0) hr x z]
  simp [one,two,three,includeSlot,joint]

end Corner.ShapePulse
