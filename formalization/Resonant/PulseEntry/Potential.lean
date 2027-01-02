module
public import Resonant.PulseEntry.Line

@[expose] public noncomputable section
namespace Corner.PulseEntry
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
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}
open PulseEntry
variable {A₁ : ℝ → Field N} {f₁ : Line} {M : Field N → ℝ}
  {b₀ : Piece ν d D L W η K P Q U X}

def rise (f : Batch ι N) : Batch ι N := fun e t h x => 2 * f e t h x / h

def potential (d : Data N) (U : Family N) (P Q : ι → Field N) (X : Field N → Family N) :
    Batch ι N := fun e t => Corner.Z (datum d P Q e t) (path P Q (trial U X) e t)

lemma split_potential :
    potential d U P Q X = PulseBatch.lift (Corner.Z d U) + rise (path P Q X) := by
  ext
  simp [potential,Corner.Z,path,datum,Data.mean,trial,fixed,PulseBatch.lift,rise]
  ring

lemma rise_bound (hf : Uniform K 3 f) : Uniform K 2 (rise f) := by
  have hu := (const_est K 0 2).times (hpwr_est K 0 (-1)) (c := -1) (by norm_num)
  apply (hf.by_coeff (of_est hu) (c := 2) (by norm_num)).congr
  filter_upwards [small] with h hh e t x _
  have hc : ContinuousAt (fun z : Point N => z.1.2) ((t,h),x) := continuousAt_fst.snd
  filter_upwards [hc.eventually (lt_mem_nhds hh.1)] with z hz
  have ht : 0 < z.1.2 := hz
  simp only [view,Pi.mul_apply,PulseBatch.lift,rise,hpwr,Real.rpow_neg ht.le,Real.rpow_one]
  ring

lemma log_grade (hf : Grade K 1 (i+n) a f) : Grade K 1 n a (logged i f) := by
  induction i generalizing f with
  | zero => rw [logged_zero]; simpa using hf
  | succ i ih =>
    rw [Nat.succ_add] at hf
    exact (ih (hf.2 (some none))).congr (hf.ready.logged_succ i).symm

lemma Piece.initial (b₀ : Piece ν d D L W η K P Q U X) :
    Est d.closed expo (-1) (Corner.Z d U) := by
  have hp := (fixed_est b₀.geom.compact b₀.geom.mean_smooth).loss expo_pos.le
  have he := (const_est d.closed expo 2).times (b₀.prep.amp.sub hp) (c := 0) (by norm_num)
  refine (he.times (hpwr_est _ _ (-1)) (c := -1) (by norm_num)).congr
    (near_on (subset_univ _) isOpen_univ fun h hh x _ => ?_)
  simp only [Pi.sub_apply,fixed,hpwr,Real.rpow_neg hh.le,Real.rpow_one,Corner.Z,
    div_eq_mul_inv]

lemma Piece.potential_bound (b₀ : Piece ν d D L W η K P Q U X) (j l : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ d.closed,
      LineField d d.closed (fun t => logged j (potential d U P Q X) e t h)
        (fun p => ‖iteratedFDeriv ℝ l p x‖) (C*h^(-C)) := by
  let n := j + (l+1)
  let a : ℝ := -1 - n*expo
  have ha : a ≤ -1 := sub_le_self _ (mul_nonneg (by positivity) expo_pos.le)
  have h₀ := lift_stage (ι := ι) (FiniteMean.remove_loss (b₀.initial n)
    (b := a) (by unfold a; linarith))
  have hs : Grade d.closed 1 n a (potential d U P Q X) := by
    rw [split_potential]
    exact h₀.add (((rise_bound b₀.bound).lower (by linarith)) n)
  have he := log_grade (i := j) (n := l+1) hs
  obtain ⟨A,hA,hv⟩ := he.1.norm
  obtain ⟨B,hB,hw⟩ := (he.2 none).norm
  let C := max (-a) (max A B)
  have hc : 0 < C := lt_max_of_lt_right (lt_max_of_lt_left hA)
  refine ⟨C,hc,?_⟩
  filter_upwards [he.ready,hv,hw,small] with h hr hv hw hh e x hx
  have ht := Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le
    (show -C ≤ a by exact neg_le.mp (le_max_left _ _))
  refine ⟨fun y hy => at_x (slice (hr e 0 _ hy)), (hv e x hx).trans
    (mul_le_mul (le_max_of_le_right (le_max_left ..)) ht (by have := hh.1; positivity) hc.le),
    _,hr.variation b₀.geom e,(hw e x hx).trans ?_⟩
  exact mul_le_mul (le_max_of_le_right (le_max_right ..)) ht (by have := hh.1; positivity) hc.le


end Corner.PulseEntry
