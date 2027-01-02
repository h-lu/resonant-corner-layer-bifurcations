module
public import Resonant.FiniteMean.Product
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

def lap (F : Controls → Family N) : Controls → Family N := fun u h => Lap (F u h)

lemma Bound.lap (hf : Bound K a F) : Bound K a (FiniteMean.lap F) := by
  induction hf with
  | @term R U hr hu =>
    have h := hu.lap
    rw [sub_zero,sub_zero] at h
    apply (Bound.term hr h).congr
    filter_upwards [hu.smooth.near_two] with t ht x hx
    filter_upwards [ht _ hx] with ⟨s,y⟩ hy u
    exact (InnerProductSpace.laplacian_smul (R u) hy).symm
  | @add F G hf hg i j =>
    apply (i.add j).congr
    filter_upwards [hf.finite_order 2,hg.finite_order 2] with t ht ht' x hx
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

lemma Bound.act (hf : Bound K a F) : Bound K a (fun u => actD none (F u)) := by
  induction hf with
  | @term R U hr hu =>
    have h := hu.act none
    rw [RefBuild.cost,sub_zero] at h
    apply (Bound.term hr h).congr
    refine Eventually.of_forall fun t x _ => Eventually.of_forall fun z u => ?_
    change R u * (z.1 * deriv (fun s => U s z.2) z.1) =
      z.1 * deriv (fun s => R u * U s z.2) z.1
    rw [deriv_const_mul_field,mul_left_comm]
  | @add F G hf hg i j =>
    apply (i.add j).congr
    filter_upwards [hf.finite_order 1,hg.finite_order 1] with t ht ht' x hx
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

lemma Bound.logs (hf : Bound K a F) (i : ℕ) :
    Bound K a (fun u => RefBuild.logs i (F u)) := by
  induction i generalizing F with
  | zero => simpa only [logs_zero]
  | succ i ih =>
    apply (ih hf.act).congr
    filter_upwards [hf.finite_order 1] with t ht x hx
    filter_upwards [ht _ hx] with ⟨s,y⟩ hz u
    exact (logs_succ (hz u) i).symm

lemma Bound.div_sq (hf : Bound K a F) :
    Bound K (a-2) (fun u h x => F u h x / h^2) := by
  apply (hf.times (Bound.const (hpwr_est K 0 (-2))) (c := a-2) (by linarith)).congr
  filter_upwards [RefBuild.small] with t ht x _
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht.1)] with ⟨s,y⟩ hs u
  change F u s y * s^(-(2:ℝ)) = _
  rw [Real.rpow_neg (le_of_lt hs),Real.rpow_two,← div_eq_mul_inv]


end Corner.FiniteMean
