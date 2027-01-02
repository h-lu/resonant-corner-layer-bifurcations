module
public import Resonant.NormalODE.Symbol

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {V f g u w : Line} {v : Normal} {a b c r s t δ : ℝ}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G : X → Line} {σ : ℝ} {m n : ℤ} {i j k : ℕ}

variable {p q : X → ℝ}



def stretch (F : X → Line) (p : X → ℝ) := fun x s => F x (p x*s)
def Positive (O : Set X) (p : X → ℝ) :=
  (∀ x ∈ O, ContDiffAt ℝ ∞ p x) ∧ ∀ x ∈ O, 0 < p x

lemma Positive.inverse (hp : Positive O p) : Positive O (fun x => (p x)⁻¹) :=
  ⟨fun x hx => (hp.1 x hx).inv (hp.2 x hx).ne',fun x hx => inv_pos.mpr (hp.2 x hx)⟩

lemma Positive.power (hp : Positive O p) (m : ℤ) :
    ∀ x ∈ O, ContDiffAt ℝ ∞ (fun y => p y ^ m) x :=
  fun x hx => by
    simp_rw [← Real.rpow_intCast] 
    exact (hp.1 x hx).rpow_const_of_ne (hp.2 x hx).ne'

lemma Positive.max (hp : Positive O p) (hs : K ⊆ O) (hc : IsCompact K) (m : ℤ) :
    ∃ C > 0, ∀ x ∈ K, p x ^ m ≤ C := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => p x ^ m) K from
      fun x hx => (hp.power m x (hs hx)).continuousAt.continuousWithinAt)
  exact ⟨|C|+1,by positivity,fun x hx => (le_abs_self _).trans
    ((hC x hx).trans (by linarith [le_abs_self C]))⟩

lemma Positive.large (hp : Positive O p) (hs : K ⊆ O) (hc : IsCompact K) {Q : ℝ → Prop}
    (h : ∀ᶠ t in atTop, Q t) : ∀ᶠ t in atTop, ∀ x ∈ K, Q (p x*t) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  obtain ⟨C,hC,hC'⟩ := hp.max hs hc (-1)
  filter_upwards [eventually_ge_atTop (C*M)] with t ht x hx
  apply (hM _ _).1
  rw [← inv_mul_le_iff₀ (hp.2 _ (hs hx))]
  apply le_trans _ ht
  exact mul_le_mul_of_nonneg_right (by simpa using hC' x hx) (hM M le_rfl).2.le

lemma Size.dilate (h : Size O σ m F) (hp : Positive O p) : Size O σ m (stretch F p) := by
  intro K hs hc
  obtain ⟨C,hC,H⟩ := h K hs hc
  obtain ⟨D,hD,hD'⟩ := hp.max hs hc m
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hp.large hs hc H,eventually_gt_atTop (0:ℝ)] with t ht ht' x hx
  have h1 := ht x hx x hx
  rw [mul_zpow,← mul_assoc C] at h1
  rw [stretch,mul_left_comm]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hD' x hx) hC.le) (by positivity))

lemma Reg.dilate (h : Reg O F) (hp : Positive O p) : Reg O (stretch F p) :=
  fun x hx t => (h x hx (p x*t)).comp (f := fun z : X × ℝ => (z.1,p z.1*z.2)) (x,t)
    (contDiffAt_fst.prodMk (((hp.1 _ hx).comp (x,t) contDiffAt_fst).mul contDiffAt_snd))

def time (X : Type) := fun (_ : X) (t : ℝ) => t
lemma time_order (hσ : σ = -1 ∨ σ = 1) : Order O σ 1 (time X) := by
  apply free (f := id) contDiff_id
  exact ⟨1,one_pos,(eventually_gt_atTop (0:ℝ)).mono fun t ht => by
    rcases hσ with rfl|rfl <;> simp [abs_of_pos ht]⟩

lemma pd_dilate (h : Reg O F) (hp : Positive O p) (hx : x ∈ O) (e : X) :
    pd (stretch F p) e x =
      (stretch (pd F e) p + coeff (fun y => fderiv ℝ p y e) *
        (time X * stretch (rd F 1) p)) x := by
  ext t
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (((hp.1 _ hx).differentiableAt (by simp)).hasFDerivAt.mul_const t)
  have hh := ((h x hx (p x*t)).differentiableAt (by simp)).hasFDerivAt.comp x ht
  have hd := DFunLike.congr_fun hh.fderiv e
  change pd (stretch F p) e x t =
    fderiv ℝ (Function.uncurry F) (x,p x*t) (e,t*fderiv ℝ p x e) at hd
  rw [mul_comm t] at hd
  rw [hd,show (e,fderiv ℝ p x e*t) = (e,0) + (fderiv ℝ p x e*t) • (0,(1:ℝ)) by simp,
    map_add,map_smul,horizontal h hx,vertical h hx]
  simp only [Pi.add_apply,Pi.mul_apply,coeff,time,stretch,rd,iteratedDeriv_one,smul_eq_mul,mul_assoc]



lemma Symbol.stretch_rates (h : Symbol O σ m F) (ho : IsOpen O) (hp : Positive O p)
    (hσ : σ = -1 ∨ σ = 1) (i : ℕ) : Rates O σ m (stretch F p) i := by
  induction i generalizing F m with
  | zero => exact h.order.size.dilate hp
  | succ i ih =>
    refine ⟨h.order.size.dilate hp,fun e => ?_⟩
    let q := fun y => fderiv ℝ p y e
    have hq : Order O σ 0 (coeff q) :=
      coefficient (fun x hx => ((hp.1 x hx).fderiv_right (by simp)).clm_apply contDiffAt_const)
    have h1 := (h.dir ho e).reg.dilate hp
    have h2 := (h.line 1).reg.dilate hp
    have h3 := time_order (O := O) hσ
    have h4 := (h3.rates i).mul (ih (h.line 1)) ho h3.reg h2
    have h5 := (hq.rates i).mul h4 ho hq.reg (h3.reg.mul h2)
    rw [show (0:ℤ)+(1+(m-(1:ℕ))) = m by omega] at h5
    exact ((ih (h.dir ho e)).add h5 ho h1 (hq.reg.mul (h3.reg.mul h2))).congr ho
      fun x hx => pd_dilate h.reg hp hx e

lemma Symbol.dilate (h : Symbol O σ m F) (ho : IsOpen O) (hp : Positive O p)
    (hσ : σ = -1 ∨ σ = 1) : Symbol O σ m (stretch F p) := by
  intro j
  have hh := h.line j
  have ht : Order O σ (m-j) (stretch (rd F j) p) :=
    ⟨hh.reg.dilate hp,hh.stretch_rates ho hp hσ⟩
  refine (ht.by_coeff (p := fun x => p x ^ j) (fun x hx => (hp.1 x hx).pow j) ho).congr ho
    fun x hx => ?_
  exact iteratedDeriv_comp_const_mul ((h.reg.slice hx).of_le (by simp)) _

end Corner.NormalODE

