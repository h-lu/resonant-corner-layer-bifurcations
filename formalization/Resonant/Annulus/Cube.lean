module
public import Resonant.Annulus.Topology
public import Resonant.Means.Jets
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}

lemma outside (ha : Annuli d D ρ p) (hp : ∀ i, 0 < p.H i) (u : Controls) :
    EqOn (p.dataAt d u).p d.p (d.closed \ d.tube D (Ioo 0 ρ)) := by
  obtain ⟨a,b,ha,_,h⟩ := ha
  intro x hx
  have hz (i) : p.term u i x = 0 := by
    obtain ⟨_,_,hb,_,_,h₁,h₂,_⟩ := h i
    have hx' : x ∈ d.closed \ d.tube D (Icc (a*p.H i) (b*p.H i)) := by
      refine ⟨hx.1,?_⟩
      rintro ⟨y,hy,t,ht,he⟩
      exact hx.2 ⟨y,hy,t,Icc_subset_Ioo (mul_pos ha (hp i)) hb ht,he⟩
    simp only [Pulses.term,h₁ hx',h₂ hx',Pi.zero_apply,mul_zero,add_zero]
  simp only [final_mean,total,Pi.add_apply,hz,tsum_zero,add_zero]

def Oriented (p : Pulses N) (d : Data N) (U : Family N) (γ : ℝ) :=
  ∃ b : ℕ → ℝ, SeqFlat p.H b ∧ ∀ i,
    Mode d (p.H i) (U (p.H i)) (b i) (p.Ψ i) ∧
    Count d (p.H i) (U (p.H i)) {b i} 1 ∧
    (∀ l, Level d (p.H i) (U (p.H i)) l → l ≠ b i → 2*(p.H i)^p.L ≤ |l|) ∧
    2*(p.H i)^γ ≤ cube d (p.Ψ i)

lemma family (hd : Geometry d) (hl : Label d D) (hr : ρ < d.r₀)
    (ha : Annuli d D ρ p) (hh : Down p.H) (ho : Oriented p d U γ) (q : Terms p)
    (hy : ∀ g, Smooth d.closed g → Close d n ε g d.p → g ∈ Y)
    (he : ∀ k ≤ n, (∑' i, weight p k i) < ε) :
    PulseFamily d D U γ ρ Y p := by
  refine ⟨ha,ho,fun u hu => ?_,fun k _ h => q.approximate d k h,
    fun _ hu k _ h => q.continuous d hu k h⟩
  have hs : Smooth d.closed (p.dataAt d u).p := fun x hx =>
    (hd.mean_smooth x hx).add (q.smooth hu).contDiffAt
  have hx := outside ha hh.1 u
  refine ⟨hs,hy _ hs ?_,(Means.jets hd hl hr (p := (p.dataAt d u).p)
    ⟨hs,fun x h => hx ⟨h.1,?_⟩⟩).1,hx⟩
  · intro k hk x _
    rw [final_mean,add_sub_cancel_left]
    exact (q.series_bound hu _ x).trans_lt (he k hk)
  rintro ⟨y,hy,t,ht,hx⟩
  exact h.2 ⟨y,hy,t,Ioo_subset_Icc_self ht,hx⟩

end Corner.Annulus
