module
public import Resonant.PulseTrack.Central

@[expose] public noncomputable section
namespace Corner.PulseTrack
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
open PulseInput
variable {Z Z' f₀' g₀' : ι → X B} {γ₀ : ℝ} {flat : Bool}


lemma reduced_dist (hu : At B U h) (hv : At B V t) (i : ℕ) :
    dist (reduced B U i h) (reduced B V i t) ≤ dist (potential B U h) (potential B V t) := by
  rw [Real.dist_eq,reduced,reduced,hu.level,hv.level,hu.potential,hv.potential]
  exact minmax_dist hu.spectrum.spec hv.spectrum.spec hu.spectrum.base_eq hv.spectrum.base_eq i

lemma near_level (hm : Margin B U h i a) (hv : Fixed (potential B U h) b z)
    (hu : pair B z z = 1) (hl : |h^2*b| < 3*a/4) :
    level B U i h = h^2*b := by
  have ht := hm.reg
  have hf : Fixed (potential B U h) ((h^2*b)/h^2) z := by
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 ht.pos.ne')]
    exact hv
  rw [ht.potential,fixed_acts ht.pos] at hf
  by_contra hn
  have hz : z = 0 := by
    apply ht.spectrum.total
    intro j
    have he := ht.spectrum.diagonal hf j
    rw [map_smul,smul_eq_mul] at he
    rcases mul_eq_mul_right_iff.mp he with he|he
    · have hj : level B U j h = h^2*b := (ht.level j).trans he.symm
      exact False.elim (hl.not_ge (hj ▸ hm.away j (by rintro rfl; exact hn hj)))
    · exact he
  simp [hz] at hu

variable {M : Type} [NormedAddCommGroup M]
  {s : M} {C₀ : M → Family N} {h₀ : M → ℝ}

lemma level_cont (hr : ∀ᶠ x in 𝓝 s, At B (C₀ x) (h₀ x))
    (hh : ContinuousAt h₀ s) (hp : ContinuousAt (fun x => potential B (C₀ x) (h₀ x)) s)
    (i : ℕ) : ContinuousAt (fun x => level B (C₀ x) i (h₀ x)) s := by
  have hm : ContinuousAt (fun x => reduced B (C₀ x) i (h₀ x)) s := by
    rw [ContinuousAt,tendsto_iff_forall_eventually_mem]
    intro S hS
    obtain ⟨ε,he,hg⟩ := Metric.mem_nhds_iff.mp hS
    filter_upwards [hr,hp.eventually (ball_mem_nhds _ he)] with x hx hy
    exact hg ((reduced_dist hx hr.self_of_nhds i).trans_lt hy)
  simp_rw [level_eq]
  exact (hh.pow 2).mul hm

lemma margin_near (hr : ∀ᶠ x in 𝓝 s, At B (C₀ x) (h₀ x))
    (hh : ContinuousAt h₀ s) (hp : ContinuousAt (fun x => potential B (C₀ x) (h₀ x)) s)
    (hm : Margin B (C₀ s) (h₀ s) i a)
    (hg : ∀ l, l ≠ i → 9/10*a ≤ |level B (C₀ s) l (h₀ s)|) :
    ∀ᶠ x in 𝓝 s, Margin B (C₀ x) (h₀ x) i a := by
  have hs := hm.reg.pos
  have ha := hm.pos
  have hb : ∀ᶠ x in 𝓝 s, 3*a/4 < (h₀ x)^2 * (9/10*a/(h₀ s)^2 -
      dist (potential B (C₀ x) (h₀ x)) (potential B (C₀ s) (h₀ s))) := by
    refine ((hh.pow 2).mul (continuousAt_const.sub (hp.dist continuousAt_const))).eventually
      (lt_mem_nhds ?_)
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,dist_self,sub_zero]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')]
    linarith
  have hc := (level_cont hr hh hp i).abs.eventually (gt_mem_nhds hm.center)
  filter_upwards [hr,hc,hb] with x hx hc hb
  refine ⟨hx,ha,hc,fun l hl => ?_⟩
  rw [level_eq,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply hb.le.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hk := hg l hl
  rw [level_eq,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm ((h₀ s)^2)] at hk
  have hd := reduced_dist hx hm.reg l
  rw [Real.dist_eq,abs_sub_comm] at hd
  have hj := (abs_sub_abs_le_abs_sub _ _).trans hd
  linarith only [hj,(div_le_iff₀ (sq_pos_of_pos hs)).mpr hk]

end Corner.PulseTrack
