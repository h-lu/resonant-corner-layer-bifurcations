module
public import Resonant.PulseCoeff.Stage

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

lemma add_jet (hf : Expansion K a F) (hg : Expansion K a G) (m : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ j,
      higher (F+G) m j h =ᶠ[𝓝 x] higher F m j h + higher G m j h := by
  filter_upwards [hf.joint,hg.joint] with h h₁ h₂ x hx j
  have h₀ : ContinuousAt (fun y => ((0:ℝ),h,y)) x :=
    continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [h₀.eventually (((h₁ _ hx j 0).of_le
    (by simp : (m:ℕ∞ω) ≤ ∞)).eventually (by simp)),
    h₀.eventually (((h₂ _ hx j 0).of_le (by simp : (m:ℕ∞ω) ≤ ∞)).eventually (by simp))]
    with y hy hz
  exact iteratedDeriv_add (hy.comp (f := fun b => (b,h,y)) 0
    (contDiffAt_id.prodMk contDiffAt_const)) (hz.comp (f := fun b => (b,h,y)) 0
    (contDiffAt_id.prodMk contDiffAt_const))

lemma estimate (hf : Expansion K a F) (m k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ j,
      ‖iteratedFDeriv ℝ k (higher F m j h) x‖ ≤ C*h^a := by
  induction hf with
  | @term R U hr hu =>
    obtain ⟨b,hb,hR⟩ := hr.bound m
    obtain ⟨c,hc,hU⟩ := est_jet hu k
    refine ⟨b*c,mul_pos hb hc,?_⟩
    filter_upwards [hU,hu.smooth] with h he hs x hx j
    have eq : higher (atom R U) m j h = iteratedDeriv m (curve R j) 0 • U h := by
      ext y
      exact iteratedDeriv_mul_const_field (curve R j) (U h y)
    rw [eq,iteratedFDeriv_const_smul_apply ((at_x (hs _ hx)).of_le (by simp)),
      norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (hR j) (he _ hx) (norm_nonneg _) hb.le
  | @add F G hf hg i j =>
    obtain ⟨b,hb,hi⟩ := i
    obtain ⟨c,hc,hj⟩ := j
    refine ⟨b+c,add_pos hb hc,?_⟩
    filter_upwards [hi,hj,hf.spatial m,hg.spatial m,add_jet hf hg m]
      with h h₁ h₂ h₃ h₄ h₅ x hx j
    rw [((h₅ _ hx j).iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_add_apply ((h₃ _ hx j).of_le (by simp))
        ((h₄ _ hx j).of_le (by simp)),add_mul]
    exact (norm_add_le ..).trans (add_le_add (h₁ _ hx j) (h₂ _ hx j))
  | @congr F G hf he i =>
    obtain ⟨b,hb,hi⟩ := i
    refine ⟨b,hb,?_⟩
    filter_upwards [hi,he] with h hh ht x hx j
    have h₀ : higher F m j h =ᶠ[𝓝 x] higher G m j h := by
      have hc : ContinuousAt (fun y => (h,y)) x := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.eventually (ht _ hx)] with y hy
      exact congrArg (fun g : Line => iteratedDeriv m g 0) (funext fun b => hy (alongControl j b))
    rw [← (h₀.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hh _ hx j



abbrev part (F : Controls → Family N) (m l : ℕ) :=
  higher (fun u => RefBuild.logs l (F u)) m

structure Window (d : Data N) (F : Controls → Family N) (i : ℕ) (r : ℝ) : Prop where
  joint : ∀ h ∈ Icc (r/2) (2*r), ∀ x ∈ d.closed, ∀ j b,
    ContDiffAt ℝ ∞ (active F j) (b,h,x)
  size : ∀ h ∈ Icc (r/2) (2*r), ∀ k ≤ i, ∀ l ≤ i, ∀ m ≤ i, ∀ x ∈ d.closed, ∀ j,
    ‖iteratedFDeriv ℝ k (part F m l j h) x‖ ≤ r^2

lemma window (hf : Expansion d.closed 3 F) (i : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Window d F i r := by
  have he (k l m : ℕ) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h ∈ Icc (r/2) (2*r),
      ∀ x ∈ d.closed, ∀ j, ‖iteratedFDeriv ℝ k (part F m l j h) x‖ ≤ r^2 := by
    obtain ⟨C,hc,hh⟩ := estimate (hf.logs l) m k
    have ht := on_power hc 2
    rw [show ((2:ℕ):ℝ)+1 = 3 by norm_num] at ht
    filter_upwards [on_window hh,ht] with r h₁ h₂ h hw x hx j
    exact (h₁ _ hw _ hx j).trans (h₂ _ hw)
  filter_upwards [on_window hf.joint,
    (eventually_all_finite (finite_Iic i)).mpr (fun k _ =>
      (eventually_all_finite (finite_Iic i)).mpr fun l _ =>
        (eventually_all_finite (finite_Iic i)).mpr fun m _ => he k l m)] with r hs hr
  exact ⟨hs,fun h ht _ hk _ hl _ hm => hr _ hk _ hl _ hm _ ht⟩


end Corner.PulseCoeff
