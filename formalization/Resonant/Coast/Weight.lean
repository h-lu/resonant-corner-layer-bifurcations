module
public import Resonant.Coast.Ray
public import Resonant.Reflecting.Gradient

@[expose] public noncomputable section
namespace Corner.Coast
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}

def oscillation (C : ℝ) (q : Field N) (z : E N) := 2 + Real.sin (24*C*q z)

lemma osc_smooth (H : Defining d q) (C : ℝ) : Smooth d.closed (oscillation C q) :=
  fun x hx => contDiffAt_const.add (contDiffAt_const.mul (H.smooth x hx)).sin

lemma osc_normal (H : Defining d q) (C : ℝ) (hx : x ∈ frontier d.Ω) :
    fderiv ℝ (oscillation C q) x (normal q x) = 24*C*‖gradient q x‖ := by
  have h := (((H.edge _ hx).diff.hasFDerivAt.const_mul (24*C)).sin).const_add 2
  unfold oscillation
  erw [h.fderiv]
  simp [(H.edge _ hx).zero,normal_derivative]

lemma weight (M : Motion atTop B d P Q) :
    ∃ K > 0, ∃ p : ℕ → Field N, ∀ᶠ i in atTop, Reflecting.Weight (B i) (p i) K := by
  obtain ⟨q,hq,hu⟩ := fixed M.limit
  obtain ⟨C,hC,hc⟩ := surface M
  have hs := osc_smooth hq C
  obtain ⟨L,hL,h₁⟩ := bound_pulled M hs 1
  obtain ⟨U,hU,h₂⟩ := bound_pulled M hs 2
  refine ⟨max L (N*U),lt_max_of_lt_left hL,fun i => oscillation C q ∘ Q i,?_⟩
  filter_upwards [hc,h₁,h₂,lower M hq.smooth hu] with i hi h₁ h₂ h₃
  have he := pull_defining (M.coord i) M.limit (M.valid i) hq
  refine ⟨M.valid i,?_,?_⟩
  · intro x hx
    have ht := h₁ x hx
    rw [norm_iteratedFDeriv_one] at ht
    refine ⟨(osc_smooth he C x hx).of_le (by simp),?_,?_,ht.trans (le_max_left ..),?_⟩
    · simp only [Function.comp_apply,oscillation]
      linarith [Real.neg_one_le_sin (24*C*q (Q i x))]
    · simp only [Function.comp_apply,oscillation]
      linarith [Real.sin_le_one (24*C*q (Q i x))]
    exact (Locality.lap_norm _ _).trans ((mul_le_mul_of_nonneg_left (h₂ _ hx)
      (Nat.cast_nonneg N)).trans (le_max_right ..))
  intro x hx
  let n := normal (q ∘ Q i) x
  have hn := he.out hx
  have hd : 12*C ≤ fderiv ℝ (oscillation C q ∘ Q i) x n := by
    change _ ≤ fderiv ℝ (oscillation C (q ∘ Q i)) x (normal (q ∘ Q i) x)
    rw [osc_normal he C hx]
    nlinarith [h₃ x hx]
  refine ⟨n,hn,lt_of_lt_of_le (by positivity) hd,fun y hy => ?_⟩
  have h := closed_chord (M.valid i) he hC hx (hi x hx n hn) hy
  linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (dist x y))]

lemma family {S : Set (Data N)} (hs : SmoothCompactData S) :
    ∃ K > 0, ∀ d ∈ S, ∃ p, Reflecting.Weight d p K := by
  by_contra! hn
  choose B hb hh using fun i : ℕ => hn (i+1) (by positivity)
  obtain ⟨σ,hσ,d,hd,P,Q,M⟩ := extract hs hb
  obtain ⟨K,hK,p,hp⟩ := weight M
  obtain ⟨i,hi,hu⟩ := (hp.and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hσ.tendsto_atTop).eventually
      (eventually_ge_atTop K))).exists
  change K ≤ (σ i : ℝ) at hu
  have ht : K ≤ (σ i : ℝ)+1 := by linarith
  refine hh (σ i) (p i) ⟨hi.domain,fun x hx => ?_,hi.edge⟩
  have a := hi.point x hx
  exact ⟨a.smooth,a.lower,a.upper,a.gradient.trans ht,a.laplacian.trans ht⟩

end Corner.Coast
