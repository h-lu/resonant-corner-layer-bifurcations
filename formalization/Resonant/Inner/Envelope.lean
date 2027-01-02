module
public import Resonant.Inner.Region

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Prescription
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {g φ : Field N} {χ : RealChart N} {M m i j k : ℕ}
  {H L T K P a b c r t h s γ p₀ d₀ J₂ β θ C ε ρ : ℝ} {ι : Type} {R : Regime ι}
  {p : Pulses N} {A₀ : Past N} {Ξ : ℕ → Controls → ScalarChart N}
  {W : Refs N} {Y : Set (Field N)} {w : Windows} {u : Code → Controls}
  {I J : ℕ → ℕ} {F : Code → ℕ → Chart N} {G : Code → Field N}

/-- An empty solution set gives zero. At other times take the supremum of
the actual absolute errors, normalized by h, over the whole control cube. -/
def distances (p : Pulses N) (d : Data N) (D : Set (E N)) (W : Refs N) (w : Windows)
    (a : ℝ) (m : ℕ) (θ C h : ℝ) : Set ℝ :=
  insert 0 {s | h ∈ region w C ∧ ∃ r, Box r ∧
    let e := p.dataAt d r
    ∃ g, Layer e D a m θ h g ∧ ∃ x ∈ e.closed, s = |(g - W e D h) x| / h}

lemma distance_upper (hn : NearLayers p d D W w a m θ C) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h^K ∈ upperBounds (distances p d D W w a m θ C h) := by
  have he := eventually_inf_principal.mp (hn (K+1))
  filter_upwards [he,eventually_mem_nhdsWithin] with h he hh y hy
  change 0 < h at hh
  rcases hy with rfl | ⟨hr,r,hb,g,hg,x,hx,rfl⟩
  · exact Real.rpow_nonneg hh.le _
  rw [div_le_iff₀ hh,← Real.rpow_add_one hh.ne']
  exact he hr r hb g hg _ hx

theorem envelope (hn : NearLayers p d D W w a m θ C) :
    ∃ δ, Flat δ ∧ ∀ᶠ h in (along (region w C)).l, ∀ r, Box r →
      let e := p.dataAt d r
      ∀ g, Layer e D a m θ h g → ComparisonField e D (W e D) h (δ h) g := by
  let S := distances p d D W w a m θ C
  let δ := fun h => sSup (S h)
  have hz (h) : 0 ∈ S h := Or.inl rfl
  refine ⟨δ,fun k _ => ⟨1,one_pos,?_⟩,eventually_inf_principal.mpr ?_⟩
  · filter_upwards [distance_upper hn k] with h hh
    have hδ : 0 ≤ δ h := le_csSup ⟨_,hh⟩ (hz h)
    rw [abs_of_nonneg hδ,one_mul]
    exact csSup_le ⟨0,hz h⟩ hh
  filter_upwards [distance_upper hn 0,eventually_mem_nhdsWithin] with h hh hp hr r hb _ g hg
  refine Or.inr ⟨hg.2.1.1,hg.2.2,fun x hx => ?_⟩
  rw [mul_comm,← div_le_iff₀ (show 0 < h from hp)]
  exact (le_csSup (s := S h) ⟨_,hh⟩ (Or.inr ⟨hr,r,hb,g,hg,x,hx,rfl⟩)).trans
    (le_abs_self _)

end Corner.Inner
