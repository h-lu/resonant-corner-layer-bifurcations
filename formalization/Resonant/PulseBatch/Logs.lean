module
public import Resonant.PulseBatch.Estimates
public import Resonant.Away.Directional
public import Resonant.FirstTrace.Transfer

@[expose] public noncomputable section
namespace Corner.PulseBatch
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}

def logged (i : ℕ) (f : Batch ι N) : Batch ι N := fun e t => RefBuild.logs i (f e t)

lemma logged_zero (f : Batch ι N) : logged 0 f = f := by
  ext e t
  simp [logged,logs_zero]

lemma Ready.logged_succ (hf : Ready K f) (i : ℕ) :
    LocalEq K (logged (i+1) f) (logged i (PulseBatch.act (some none) f)) := by
  filter_upwards [hf] with h hh e t x hx
  filter_upwards [((hh e t x hx).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)]
    with ⟨⟨s,r⟩,y⟩ hy
  have hr : ContDiffAt ℝ 1 (joint (f e s)) (r,y) :=
    hy.comp (f := fun z : ℝ × E N => ((s,z.1),z.2)) (r,y)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
  exact RefBuild.logs_succ hr i

lemma Fast.logged (hf : Fast K ρ a f) (i : ℕ) : Fast K ρ a (logged i f) := by
  induction i generalizing f with
  | zero => rwa [logged_zero]
  | succ i ih => exact (ih (hf.act (some none))).congr (hf.ready.logged_succ i).symm

lemma Grade.norm (hf : Grade K ρ n a f) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n (f e 0 h) x‖ ≤ C*h^a := by
  induction n generalizing f with
  | zero => simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hf.2.bound
  | succ n ih =>
    choose B hB he using fun i : Fin N => ih (hf.2 (some (some i)))
    have h0 : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
    refine ⟨1+∑ i, B i,by positivity,?_⟩
    filter_upwards [eventually_all.mpr he,hf.ready,small] with h hh hs ht e x hx
    refine (Away.full_norm (at_x (slice (hs e 0 _ hx))) n).trans ?_
    rw [add_mul,Finset.sum_mul]
    exact (Finset.sum_le_sum fun i _ => hh i e x hx).trans
      (le_add_of_nonneg_left (mul_nonneg zero_le_one (Real.rpow_nonneg ht.1.le _)))

lemma At.line (hf : At K h f) (hx : x ∈ K) (e : ι) (t : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun s => f e s h)) (t,x) :=
  (hf e t x hx).comp (f := fun z : ℝ × E N => ((z.1,h),z.2)) (t,x)
    ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)

lemma At.variation {d : Data N} (hf : At d.closed h f) (hd : Geometry d) (e : ι) :
    FieldVariation d d.closed (fun t => f e t h) (PulseBatch.act none f e 0 h) := by
  have he : FirstTrace.Extension d.closed (fun t => f e t h) (fun t => f e t h) :=
    Eventually.of_forall fun t => ⟨fun _ _ => rfl,fun x hx =>
      ⟨at_x (slice (hf e t x hx)),hf.line hx e t⟩⟩
  exact he.variation hd

lemma Fast.norms (hf : Fast K ρ a f) (k : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (f e 0 h) x‖ ≤ C*h^a ∧
      ‖iteratedFDeriv ℝ k (PulseBatch.act none f e 0 h) x‖ ≤ C*h^a := by
  obtain ⟨A,hA,ha⟩ := (hf k).norm
  obtain ⟨B,hB,hb⟩ := (hf.act none k).norm
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  filter_upwards [ha,hb,small] with h ha hb hh e x hx
  have ht := Real.rpow_nonneg hh.1.le a
  exact ⟨(ha e x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) ht),
    (hb e x hx).trans (mul_le_mul_of_nonneg_right (le_max_right ..) ht)⟩


end Corner.PulseBatch
