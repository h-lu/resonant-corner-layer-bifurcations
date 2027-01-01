module
public import Resonant.NormalODE.Order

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



lemma Reg.congr (h : Reg O F) (ho : IsOpen O) (he : EqOn G F O) : Reg O G :=
  fun x hx s => (h x hx s).congr_of_eventuallyEq
    ((continuousAt_fst.eventually (ho.eventually_mem hx)).mono fun z hz => congrFun (he hz) z.2)

lemma Order.congr (h : Order O σ m F) (ho : IsOpen O) (he : EqOn G F O) :
    Order O σ m G :=
  ⟨h.reg.congr ho he,fun i => (h.rates i).congr ho he⟩

lemma Rates.add (h : Rates O σ m F i) (g : Rates O σ m G i) (ho : IsOpen O)
    (hf : Reg O F) (hg : Reg O G) : Rates O σ m (F+G) i := by
  induction i generalizing F G with
  | zero => exact h.size.add g.size
  | succ i ih =>
    exact ⟨h.size.add g.size,fun e => (ih (h.2 e) (g.2 e) (hf.dir e) (hg.dir e)).congr ho
      fun x hx => pd_add hf hg hx e⟩

lemma Rates.mul (h : Rates O σ m F i) (g : Rates O σ n G i) (ho : IsOpen O)
    (hf : Reg O F) (hg : Reg O G) : Rates O σ (m+n) (F*G) i := by
  induction i generalizing F G m n with
  | zero => exact h.size.mul g.size
  | succ i ih =>
    refine ⟨h.size.mul g.size,fun e => ?_⟩
    have h1 := ih h.down (g.2 e) hf (hg.dir e)
    have h2 := ih g.down (h.2 e) hg (hf.dir e)
    rw [add_comm n m] at h2
    exact (h1.add h2 ho (hf.mul (hg.dir e)) (hg.mul (hf.dir e))).congr ho fun x hx =>
      pd_mul hf hg hx e

lemma Order.add (h : Order O σ m F) (g : Order O σ m G) (ho : IsOpen O) : Order O σ m (F+G) :=
  ⟨h.reg.add g.reg,fun i => (h.rates i).add (g.rates i) ho h.reg g.reg⟩

lemma Order.mul (h : Order O σ m F) (g : Order O σ n G) (ho : IsOpen O) :
    Order O σ (m+n) (F*G) := ⟨h.reg.mul g.reg,fun i => (h.rates i).mul (g.rates i) ho h.reg g.reg⟩

lemma Rates.free {f : Line} (h : Size O σ m (fun _ => f)) (i : ℕ) :
    Rates O σ m (fun _ => f) i := by
  induction i generalizing f with
  | zero => exact h
  | succ i ih =>
    refine ⟨h,fun e => ?_⟩
    have hh : pd (fun _ : X => f) e = fun _ => (0:Line) := by ext; simp [pd]
    rw [hh]
    apply ih
    intro K _ _
    exact ⟨1,one_pos,(eventually_gt_atTop (0:ℝ)).mono fun t ht _ _ => by simp; positivity⟩

lemma free {f : Line} (hf : ContDiff ℝ ∞ f)
    (he : ∃ C > 0, ∀ᶠ t in atTop, |f (σ*t)| ≤ C*t^m) :
    Order O σ m (fun _ => f) := by
  obtain ⟨C,hC,h⟩ := he
  refine ⟨fun _ _ s => hf.contDiffAt.comp (f := Prod.snd) _ contDiffAt_snd,?_⟩
  exact Rates.free (fun K _ _ => ⟨C,hC,h.mono fun _ h _ _ => h⟩)

lemma zero (O : Set X) (σ : ℝ) (m : ℤ) : Order O σ m 0 :=
  free (f := 0) contDiff_const
    ⟨1,one_pos,(eventually_gt_atTop (0:ℝ)).mono fun t ht => by simp; positivity⟩

def coeff (p : X → ℝ) := fun (x : X) (_ : ℝ) => p x

lemma coefficient (hp : ∀ x ∈ O, ContDiffAt ℝ ∞ p x) :
    Order O σ 0 (coeff p) := by
  have hs (p : X → ℝ) (hh : ∀ x ∈ O, ContDiffAt ℝ ∞ p x) : Size O σ 0 (coeff p) := by
    intro K hk hc
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
      (show ContinuousOn p K from fun x hx => (hh x (hk hx)).continuousAt.continuousWithinAt)
    refine ⟨|C|+1,by positivity,Eventually.of_forall fun t x hx => ?_⟩
    rw [zpow_zero,mul_one,coeff,← Real.norm_eq_abs]
    exact (hC x hx).trans (by linarith [le_abs_self C])
  refine ⟨fun _ hx _ => (hp _ hx).comp (f := Prod.fst) _ contDiffAt_fst,fun n => ?_⟩
  induction n generalizing p with
  | zero => exact hs p hp
  | succ n ih =>
    exact ⟨hs p hp,fun e => ih (p := fun y => fderiv ℝ p y e)
      fun x hx => ((hp _ hx).fderiv_right (by simp)).clm_apply contDiffAt_const⟩

lemma Order.by_coeff (h : Order O σ m F) (hp : ∀ x ∈ O, ContDiffAt ℝ ∞ p x)
    (ho : IsOpen O) : Order O σ m (coeff p * F) := by
  simpa only [zero_add] using (coefficient hp).mul h ho

lemma Order.sum {ι : Type} {s : Finset ι} {f : ι → X → Line} (ho : IsOpen O)
    (h : ∀ i ∈ s, Order O σ m (f i)) : Order O σ m (∑ i ∈ s,f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx =>
      h _ (Finset.mem_insert_of_mem hx)) ho


end Corner.NormalODE

