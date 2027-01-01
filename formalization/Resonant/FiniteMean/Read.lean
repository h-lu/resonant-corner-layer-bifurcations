module
public import Resonant.FiniteMean.Square
public import Resonant.FiniteMean.Operators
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

lemma square_congr {T V₁ : Controls → Field N} (hd : Geometry d) (hf : SquareJet d T k a)
    (he : ∀ x ∈ d.closed, ∀ u, T u =ᶠ[𝓝 x] V₁ u) :
    SquareJet d V₁ k a := by
  intro u hu
  obtain ⟨hs,hb,hv⟩ := hf u hu
  refine ⟨fun _ hx => (hs _ hx).congr_of_eventuallyEq (he _ hx _).symm,fun x hx => ?_,
    fun w hw => ?_⟩
  · rw [← ((he _ hx u).iteratedFDeriv ℝ k).eq_of_nhds]
    exact hb _ hx
  obtain ⟨v,⟨h₀,h₁,h₂,h₃,_⟩,h₄⟩ := hv w hw
  refine ⟨v,⟨h₀,first_congr h₁ ?_,?_,fun j => first_congr (h₃ j) ?_,
    fun he => (strict_closure hd he).elim⟩,h₄⟩
  · exact Eventually.of_forall fun t _ hx => (he _ hx _).eq_of_nhds.symm
  · exact h₂.mono fun t ht _ hx => (ht _ hx).congr_of_eventuallyEq (he _ hx _).symm
  · exact Eventually.of_forall fun t _ hx => ((he _ hx _).iteratedFDeriv ℝ j).eq_of_nhds.symm

lemma est_jet (hf : Est K 0 a U) (j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ j (U h) x‖ ≤ C*h^a := by
  induction j generalizing U with
  | zero => simpa only [Size,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hf.size
  | succ j ih =>
    have hv (i : Fin N) : Est K 0 a (actD (some i) U) := by
      simpa only [RefBuild.cost,sub_zero] using hf.act (some i)
    choose B hB he using fun i => ih (hv i)
    have h0 : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
    refine ⟨1+∑ i, B i,by positivity,?_⟩
    filter_upwards [eventually_all.mpr he,hf.smooth,RefBuild.small] with h hh hs ht x hx
    refine (Away.full_norm (at_x (hs _ hx)) j).trans ?_
    rw [add_mul,Finset.sum_mul]
    exact (Finset.sum_le_sum fun i _ => hh i x hx).trans
      (le_add_of_nonneg_left (mul_nonneg zero_le_one (Real.rpow_nonneg ht.1.le _)))

lemma Bound.square (hd : Geometry d) (hf : Bound d.closed a F) (k : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), SquareJet d (fun u => F u h) k (C*h^a) := by
  induction hf with
  | term hr hu =>
    obtain ⟨b,hb,hr⟩ := hr
    obtain ⟨c,hc,he⟩ := est_jet hu k
    refine ⟨b*c,mul_pos hb hc,?_⟩
    filter_upwards [hu.smooth,he] with h hs hi
    rw [mul_assoc]
    exact square_term hd (fun _ hx => at_x (hs _ hx)) hr hi
  | add _ _ i j =>
    obtain ⟨b,hb,hi⟩ := i
    obtain ⟨c,hc,hj⟩ := j
    refine ⟨b+c,add_pos hb hc,?_⟩
    filter_upwards [hi,hj] with h h₁ h₂
    rw [add_mul]
    exact square_add hd h₁ h₂
  | @congr F G _ he i =>
    obtain ⟨b,hb,hi⟩ := i
    refine ⟨b,hb,?_⟩
    filter_upwards [hi,he] with h hh ht
    apply square_congr hd hh
    intro x hx u
    have he' : joint (F u) =ᶠ[𝓝 (h,x)] joint (G u) := (ht _ hx).mono fun _ hz => hz u
    exact he'.comp_tendsto (continuousAt_const.prodMk_nhds continuousAt_id)

theorem estimates (hd : Geometry d) (hf : Bound d.closed a F) (k l : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      SquareJet d (fun u x => logD l (fun t => F u t x) h) k (C*h^a) :=
  (hf.logs l).square hd k


end Corner.FiniteMean
