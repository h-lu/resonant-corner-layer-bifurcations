module
public import Resonant.Mixed.Product
public import Resonant.Isolate.Potential

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}


namespace Run
variable {σ : ι → ℝ} {u : ι → ℝ → Z} {a : ι → ℝ → ℝ}

lemma deriv (h : Run R σ P (n+1) u) :
    Run R σ P n (fun i => _root_.deriv (u i)) :=
  h.next (Cost.const R (1:ℝ))

lemma level (h : Run R σ P n u) (k : ℕ) (hk : k ≤ n) :
    P (fun i => iteratedDeriv k (u i) (σ i)) := by
  induction k generalizing u n with
  | zero => simp only [iteratedDeriv_zero]; exact h.val
  | succ k ih =>
    obtain _|n := n
    · omega
    simp only [iteratedDeriv_succ']
    exact ih h.deriv (by omega)

lemma via_deriv [Law R P] (h : Run R σ P n u)
    (hd : Run R σ P n (fun i => _root_.deriv (u i))) :
    Run R σ P (n+1) u := by
  apply h.build
  intro v hv
  refine (hd.smul (fixed hv)).congr (Eventually.of_forall fun i =>
    Eventually.of_forall fun t => ?_)
  change fderiv ℝ (u i) t (v i) = v i • fderiv ℝ (u i) t 1
  rw [← map_smul,smul_eq_mul,mul_one]

lemma via_levels [Law R P] (hr : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (u i) (σ i))
    (hj : ∀ k, k ≤ n → P (fun i => iteratedDeriv k (u i) (σ i))) : Run R σ P n u := by
  induction n generalizing u with
  | zero => exact ⟨hr,by simpa only [Test,iteratedDeriv_zero] using hj 0 le_rfl⟩
  | succ n ih =>
    apply (ih hr (fun k hk => hj k (by omega))).via_deriv
    exact ih (hr.mono fun _ hi => hi.derivWithin (by simp)) fun k hk => by
      simpa only [iteratedDeriv_succ'] using hj (k+1) (by omega)

lemma inv (h : Path R σ false n a) (hne : ∀ᶠ i in R.l, a i (σ i) ≠ 0)
    (hc : Cost R false (fun i => (a i (σ i))⁻¹)) :
    Path R σ false n (fun i t => (a i t)⁻¹) := by
  induction n with
  | zero => exact ⟨(h.reg.and hne).mono fun _ hi => hi.1.inv hi.2,hc⟩
  | succ n ih =>
    have hh := ih h.down
    apply hh.via_deriv
    apply ((h.deriv.neg.mul hh).mul hh).congr
    filter_upwards [h.reg,hne] with i hr hz
    filter_upwards [nearby hr,hr.continuousAt.eventually_ne hz] with t hd ht
    refine (hd.hasDerivAt.inv ht).deriv.trans ?_
    simp only [div_eq_mul_inv,mul_inv_rev,sq,mul_assoc]

lemma div {c : ι → ℝ → ℝ} (h : Path R σ b n c) (ha : Path R σ false n a)
    (hne : ∀ᶠ i in R.l, a i (σ i) ≠ 0) (hc : Cost R false (fun i => (a i (σ i))⁻¹)) :
    Path R σ b n (fun i t => c i t / a i t) := by
  simp only [div_eq_mul_inv]
  exact h.mul (ha.inv hne hc)

lemma clock (ht : Tendsto σ R.l (𝓝 0)) (n : ℕ) :
    Path R σ false n (fun i => timeH (R.h i)) := by
  induction n with
  | zero =>
    exact ⟨Eventually.of_forall fun _ => (Isolate.time_smooth _).contDiffAt,
      Isolate.from_move ht (Cost.h (Isolate.move ht))⟩
  | succ n ih =>
    exact ih.via_deriv (ih.congr (Eventually.of_forall fun i => Eventually.of_forall
      fun t => (Isolate.time_deriv (R.h i) t).deriv))

lemma inv_clock (ht : Tendsto σ R.l (𝓝 0)) (n : ℕ) :
    Path R σ false n (fun i t => (timeH (R.h i) t)⁻¹) :=
  (clock ht n).inv ((Isolate.move ht).pos.mono fun _ hi => hi.ne')
    (Isolate.from_move ht (Isolate.inv (Isolate.move ht)))

end Run
end Corner.Mixed
