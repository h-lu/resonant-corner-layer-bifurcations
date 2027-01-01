module
public import Resonant.PulseCoeff.Scalar

@[expose] public noncomputable section
namespace Corner.PulseCoeff
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus FiniteMean
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

variable {m : ℕ} {j₀ : ControlLine}
inductive Expansion (K : Set (E N)) (a : ℝ) : (Controls → Family N) → Prop
  | term {R : Controls → ℝ} {U : Family N} (hR : Regular R) (hf : Est K 0 a U) : Expansion K a (atom R U)
  | add {F G : Controls → Family N} : Expansion K a F → Expansion K a G → Expansion K a (F+G)
  | congr {F G : Controls → Family N} : Expansion K a F → Agree K F G → Expansion K a G

lemma Expansion.forget (h : Expansion K a F) : FiniteMean.Bound K a F := by
  induction h with
  | term hr hu => exact .term hr.first hu
  | add _ _ i j => exact i.add j
  | congr _ he i => exact i.congr he

lemma Expansion.const (hf : Est K 0 a U) : Expansion K a (fun _ => U) := by
  have he : atom 1 U = (fun _ => U) := by funext u; simp [atom]
  rw [← he]
  exact Expansion.term one hf

lemma Expansion.zero (K : Set (E N)) (a : ℝ) : Expansion K a 0 := Expansion.const (zero_est K 0 a)

lemma Expansion.lower (hf : Expansion K a F) (hb : b ≤ a) : Expansion K b F := by
  induction hf with
  | term hr hu => exact .term hr (hu.lower hb)
  | add _ _ ih ig => exact .add ih ig
  | congr _ he ih => exact .congr ih he


lemma Expansion.mul (hf : Expansion K a F) (hg : Expansion K b G) : Expansion K (a+b) (F*G) := by
  induction hf with
  | @term R U hr hu =>
    induction hg with
    | @term S V hs hv =>
      have he : atom R U * atom S V = atom (R*S) (U*V) := by
        funext u h x
        simp only [atom,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
        ring
      rw [he]
      exact .term (hr.mul hs) (hu.mul hv)
    | add _ _ i j => rw [mul_add]; exact i.add j
    | congr _ he i => exact i.congr (he.mul_left _)
  | add _ _ i j => rw [add_mul]; exact i.add j
  | congr _ he i => exact i.congr (he.mul_right _)

lemma Expansion.times (hf : Expansion K a F) (hg : Expansion K b G) (hc : c ≤ a+b) :
    Expansion K c (F*G) := (hf.mul hg).lower hc

lemma Expansion.neg (hf : Expansion K a F) : Expansion K a (-F) := by
  have h₁ := Expansion.const (const_est K 0 (-1))
  have he : (fun _ : Controls => fun _ : ℝ => fun _ : E N => (-1:ℝ)) = -1 := rfl
  rw [he] at h₁
  simpa using h₁.mul hf

lemma Expansion.sub (hf : Expansion K a F) (hg : Expansion K a G) : Expansion K a (F-G) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Expansion.sum {ι : Type} {s : Finset ι} {T : ι → Controls → Family N}
    (ht : ∀ i ∈ s, Expansion K a (T i)) : Expansion K a (∑ i ∈ s, T i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero K a
  | @insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (ht i (by simp)).add (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))

lemma Expansion.lap (hf : Expansion K a F) : Expansion K a (FiniteMean.lap F) := by
  induction hf with
  | @term R U hr hu =>
    have h := hu.lap
    rw [sub_zero,sub_zero] at h
    apply (Expansion.term hr h).congr
    filter_upwards [hu.smooth.near_two] with t ht x hx
    filter_upwards [ht _ hx] with ⟨s,y⟩ hy u
    exact (InnerProductSpace.laplacian_smul (R u) hy).symm
  | @add F G hf hg i j =>
    apply (i.add j).congr
    filter_upwards [hf.forget.finite_order 2,hg.forget.finite_order 2] with t ht ht' x hx
    filter_upwards [ht _ hx,ht' _ hx] with ⟨s,y⟩ h₁ h₂ u
    have hF : ContDiffAt ℝ 2 (F u s) y := (h₁ u).comp (f := fun z => (s,z)) y
      (contDiffAt_const.prodMk contDiffAt_id)
    have hG : ContDiffAt ℝ 2 (G u s) y := (h₂ u).comp (f := fun z => (s,z)) y
      (contDiffAt_const.prodMk contDiffAt_id)
    exact (hF.laplacian_add hG).symm
  | @congr F G _ he i =>
    apply i.congr
    filter_upwards [he] with t ht x hx
    filter_upwards [eventually_eventually_nhds.mpr (ht _ hx)] with ⟨s,y⟩ hz u
    have h₀ : joint (F u) =ᶠ[𝓝 (s,y)] joint (G u) := hz.mono fun _ hy => hy u
    have h : F u s =ᶠ[𝓝 y] G u s := h₀.comp_tendsto
      (continuousAt_const.prodMk_nhds continuousAt_id)
    exact (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds

lemma Expansion.act (hf : Expansion K a F) : Expansion K a (fun u => actD none (F u)) := by
  induction hf with
  | @term R U hr hu =>
    have h := hu.act none
    rw [RefBuild.cost,sub_zero] at h
    apply (Expansion.term hr h).congr
    refine Eventually.of_forall fun t x _ => Eventually.of_forall fun z u => ?_
    change R u * (z.1 * deriv (fun s => U s z.2) z.1) =
      z.1 * deriv (fun s => R u * U s z.2) z.1
    rw [deriv_const_mul_field,mul_left_comm]
  | @add F G hf hg i j =>
    apply (i.add j).congr
    filter_upwards [hf.forget.finite_order 1,hg.forget.finite_order 1] with t ht ht' x hx
    filter_upwards [ht _ hx,ht' _ hx] with ⟨s,y⟩ h₁ h₂ u
    have hF := ((h₁ u).comp (f := fun z => (z,y)) s
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have hG := ((h₂ u).comp (f := fun z => (z,y)) s
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    exact (mul_add s _ _).symm.trans (congrArg (s * ·) (deriv_add hF hG).symm)
  | @congr F G _ he i =>
    apply i.congr
    filter_upwards [he] with t ht x hx
    filter_upwards [eventually_eventually_nhds.mpr (ht _ hx)] with ⟨s,y⟩ hz u
    exact act_congr (h := s) (x := y) (f := F u) (g := G u) (hz.mono fun _ hy => hy u) none

lemma Expansion.logs (hf : Expansion K a F) (i : ℕ) :
    Expansion K a (fun u => RefBuild.logs i (F u)) := by
  induction i generalizing F with
  | zero => simpa only [logs_zero]
  | succ i ih =>
    apply (ih hf.act).congr
    filter_upwards [hf.forget.finite_order 1] with t ht x hx
    filter_upwards [ht _ hx] with ⟨s,y⟩ hz u
    exact (logs_succ (hz u) i).symm



end Corner.PulseCoeff
