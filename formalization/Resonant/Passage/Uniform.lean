module
public import Resonant.Passage.Endpoint

@[expose] public noncomputable section
namespace Corner.Passage
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}


lemma tiny (v : Normal) (M : Cylinder) (S : Scale) (γ C : ℝ) :
    Tendsto (fun h => drift v M S γ h (C * Trial.rate h) + h * span v M)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := (((((Trial.small.const_mul C).const_mul 4).mul_const (radius S γ)).add
    ((hh.mul_const (avg (betaZero v M))).abs)).add hh).const_mul (4 * span v M / gap v M)
  simpa [drift] using he.add (hh.mul_const (span v M))

lemma setup (hv : Calibrated v) (hm : ModelSmooth M) (hl : Enumerates v M L)
    (hb : Band.Tube v M) (hs : S.L.potential = v.lower) :
    ∃ γ > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Setup v M S L γ h (C * Trial.rate h) := by
  obtain ⟨γ,G⟩ := ground hv hs
  have ha := hv.2.2.2.2.1
  have D := shrink ha G
  obtain ⟨C,hC,hw⟩ := windows hv hm hl hb D
  have ht := Trial.small.const_mul C
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := hh.mul_const M.ρ
  rw [mul_zero] at ht
  rw [zero_mul] at he
  refine ⟨_,D.pos,C,hC,?_⟩
  filter_upwards [hw,ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    he.eventually (ge_mem_nhds zero_lt_one),
    (tiny v M S (min γ (v.a/2)) C).eventually (ge_mem_nhds (half_pos D.pos))]
      with h hu ht he hx
  exact ⟨hu,ht,ha,min_le_right ..,he,hx⟩

def Quasi (v : Normal) (M : Cylinder) (S : Scale) :=
  ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ δ, ∀ F : Arc S M h δ, Hits v F (A * h^2)

def Sharp (v : Normal) (M : Cylinder) (L : Levels) (c C h : ℝ) :=
  ∀ n m, NearEnergy v M L c h n m → ∀ s, |L h n m s - waveCompare v M h n m| ≤ C*h^2

lemma small_square (hc : 0 < c) (A : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), A*h^2 ≤ h*c := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := hh.const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hc),self_mem_nhdsWithin] with h he hx
  exact le_trans (le_of_eq (by ring : A*h^2 = h*(A*h))) (mul_le_mul_of_nonneg_left he (le_of_lt hx))

theorem sharp (hv : Calibrated v) (hm : ModelSmooth M) (hf : M.toroidal = false)
    (hl : Enumerates v M L) (hb : Band.Tube v M) (hs : S.L.potential = v.lower)
    (hq : Quasi v M S) :
    ∃ c > 0, ∃ A > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Sharp v M L c A h := by
  obtain ⟨γ,hγ,C,_,hw⟩ := setup hv hm hl hb hs
  obtain ⟨A,hA,ht⟩ := hq
  have hp := pos_gap hv.2.2.2.2.1 hm.1
  refine ⟨γ/8,by positivity,A,hA,?_⟩
  filter_upwards [hw,ht,small_square hp (4*A)] with h H he hx n m hn σ
  exact H.near hf (by positivity) (by linarith only [hx]) (he _ _) le_rfl hn σ


end Corner.Passage
