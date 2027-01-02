module
public import Proofs.Upper

/-! The cutoff force has a primitive on the whole line, including across both
cutoff points. This lets the shooting argument test the sign of the energy
without positing any bound on a trajectory. -/
@[expose] public noncomputable section
namespace Tangential.Lower
open Set Filter MeasureTheory
open scoped Topology

def d (V : Line) (hV : IsUpper V) : Shot :=
  ⟨fun s => 2*V s, continuous_const.mul hV.continuous, -1, 10000, by norm_num, 0⟩

def z := clip 10000
lemma cz : Continuous z := by unfold z clip; fun_prop
lemma nz (x : ℝ) : 0 ≤ z x := clip_nonneg _ _
lemma mz : Monotone z := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
lemma ez {x : ℝ} (h : 0 ≤ x) (hh : x ≤ 10000) : z x = x := clip_eq h hh

def J (x : ℝ) := ∫ y in (0:ℝ)..x, z y
def K (x : ℝ) := ∫ y in (0:ℝ)..x, z y ^ 2
def potential (p x : ℝ) := p * J x - K x
def energy (p x v : ℝ) := v^2 / 2 - potential p x

lemma prim_deriv (f : Line) (h : Continuous f) (x : ℝ) :
    HasDerivAt (fun u => ∫ y in (0:ℝ)..u, f y) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt
lemma dJ (x : ℝ) : HasDerivAt J (z x) x := prim_deriv z cz x
lemma dK (x : ℝ) : HasDerivAt K (z x ^ 2) x := prim_deriv _ (cz.pow 2) x
lemma cJ : Continuous J := continuous_iff_continuousAt.mpr fun x => (dJ x).continuousAt
lemma cK : Continuous K := continuous_iff_continuousAt.mpr fun x => (dK x).continuousAt

lemma JK_zero {x : ℝ} (h : x ≤ 0) : J x = 0 ∧ K x = 0 := by
  have he : ∀ y ∈ uIcc 0 x, z y = 0 := by
    rw [uIcc_of_ge h]; exact fun y hy => clip_of_nonpos _ hy.2
  constructor
  · exact (intervalIntegral.integral_congr he).trans intervalIntegral.integral_zero
  · exact (intervalIntegral.integral_congr (f := fun y => z y ^ 2) (g := fun _ => (0:ℝ))
      (fun y hy => by simp [he _ hy])).trans intervalIntegral.integral_zero

lemma J_nonneg (x : ℝ) : 0 ≤ J x := by
  rcases le_total x 0 with hx|hx
  · exact (JK_zero hx).1.ge
  exact intervalIntegral.integral_nonneg hx (fun y _ => nz _)

lemma potential_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) (h : z x ≤ p) :
    0 < potential p x := by
  unfold potential J K
  rw [sub_pos, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx
    (cz.pow 2).continuousOn (continuous_const.mul cz).continuousOn
  · intro y hy
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((mz hy.2).trans h) (nz y)
  · let y := min (min (p/2) x) 1
    have hy : 0 < y := by unfold y; positivity
    have hy1 : y ≤ 1 := min_le_right _ _
    have hyp : y ≤ p/2 := (min_le_left _ _).trans (min_le_left _ _)
    refine ⟨y,⟨hy.le,(min_le_left _ _).trans (min_le_right _ _)⟩,?_⟩
    change z y ^ 2 < p * z y
    rw [ez hy.le (by linarith),sq]
    exact mul_lt_mul_of_pos_right (by linarith) hy

variable {V : Line} (hV : IsUpper V)

def E (a t : ℝ) := energy (2*V t) ((d V hV).u a t) ((d V hV).v a t)

lemma contE (t : ℝ) : Continuous (fun a => E hV a t) := by
  have hu : Continuous fun a => (d V hV).u a t :=
    (d V hV).cont_u.comp (continuous_id.prodMk continuous_const)
  have hv : Continuous fun a => (d V hV).v a t :=
    (d V hV).cont_v.comp (continuous_id.prodMk continuous_const)
  exact ((hv.pow 2).div_const 2).sub ((continuous_const.mul (cJ.comp hu)).sub (cK.comp hu))

lemma force (t x : ℝ) : (d V hV).accel t x = (2*V t-z x)*z x := by
  simp [Shot.accel,d,z,sub_eq_add_neg]

lemma dE (a t : ℝ) : HasDerivAt (E hV a) (-2*deriv V t*J ((d V hV).u a t)) t := by
  have hd := (hV.matched.1.differentiable (by decide) t).hasDerivAt
  have hu := (d V hV).du a t
  have hv := (d V hV).dv a t
  rw [force] at hv
  have he := ((hv.pow 2).div_const 2).sub (((hd.const_mul 2).mul ((dJ _).comp t hu)).sub
    ((dK _).comp t hu))
  convert he using 1
  · rfl
  simp only [Function.comp_apply]
  ring

lemma E_anti (a : ℝ) : AntitoneOn (E hV a) (Ici 0) := by
  have hd : Differentiable ℝ (E hV a) := fun t => (dE hV a t).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn
    hd.differentiableOn fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(dE hV a t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hV.increasing t ht).le) (J_nonneg _)

lemma E_nonneg_of_nonpos {a t : ℝ} (hu : (d V hV).u a t ≤ 0) : 0 ≤ E hV a t := by
  simp only [E,energy,potential,(JK_zero hu).1,(JK_zero hu).2,mul_zero,sub_zero]
  positivity

end Tangential.Lower

