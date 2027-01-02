module
public import Resonant.AngularLimit.Integral

@[expose] public noncomputable section
namespace Corner.AngularLimit
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}
open AngularCut
variable {L₀ R₀ R₁ r₀ r₁ T₀ E₀ : ℝ}
open AngularTest
variable {r₂ : ℝ} {seq : ℕ → ℝ → ℂ}

def Law (c : ℝ) (d₁ : ℝ → ℂ) :=
  Continuous d₁ ∧ ∀ (F : Line) (B : ℝ), Gate F B → ∀ d, Circular d → Fixed F d →
    ∀ T L : ℝ, (∀ x ∈ arc, ‖d x‖ ≤ T) → (∀ x ∈ arc, ‖complexify F x * d₁ x‖ ≤ L) →
      |AngularCut.test d d₁| ≤ c*T*L

variable {time : ℕ → ℝ} {model : ℕ → Cylinder} {degree : ℕ → ℕ}

lemma larger (ht : TendstoUniformlyOn seq d atTop arc) (K : Gate F B)
    (hb : ∀ x ∈ arc, ‖complexify F x * d x‖ ≤ L₀) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ arc, ‖complexify F x * seq n x‖ ≤ L₀ + ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε he] with n hn x hx
  have hf : ‖complexify F x‖ ≤ 1 := by simpa [complexify] using K.one x
  have hu := hn x hx
  rw [dist_eq_norm] at hu
  have hv : ‖complexify F x * d x - complexify F x * seq n x‖ ≤ ε := by
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hf).trans hu.le
  linarith only [hv,hb x hx,
    (abs_le.mp (abs_norm_sub_norm_le (complexify F x * d x) (complexify F x * seq n x))).1]

theorem law (hs : ∀ n, Sample v S γ C D A E₀ k (model n) (time n) (degree n) (seq n))
    (hh : Tendsto time atTop (𝓝[>] (0:ℝ)))
    (ht : TendstoUniformlyOn seq d₁ atTop arc) (hc : Continuous d₁) :
    Law (AngularTest.cost v S γ C D) d₁ := by
  refine ⟨hc,fun F B K d hd ha T L hT hL => ?_⟩
  have h₁ := test_limit ht hc (fun n => (hs n).circ) hd
  have h₂ : ∀ᶠ n in atTop, time n*D*B ≤ 1 := by
    have he := (((tendsto_nhdsWithin_iff.mp hh).1.mul_const D).mul_const B)
    simp only [zero_mul] at he
    exact he.eventually (ge_mem_nhds one_pos)
  have h₃ (ε : ℝ) (he : 0 < ε) :
      |AngularCut.test d d₁| ≤ AngularTest.cost v S γ C D * T * (L+ε) := by
    apply le_of_tendsto_of_tendsto h₁
      ((AngularTest.limit v S γ C D A B E₀ k T (measured S hd) (L+ε)).comp hh)
    filter_upwards [h₂,larger ht K hL he] with n hn hu
    exact (hs n).local_test K hd ha hT hu hn
  have he := (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
    Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_add L).const_mul (AngularTest.cost v S γ C D*T))
  rw [add_zero] at he
  exact ge_of_tendsto he ((eventually_mem_nhdsWithin).mono fun ε hε => h₃ ε hε)

theorem candidate (hs : ∀ n, Sample v S γ C D A E₀ k (model n) (time n) (degree n) (seq n))
    (hh : Tendsto time atTop (𝓝[>] (0:ℝ))) (ha : a ∈ arc) (hb : b ∈ arc)
    (hz : ∀ n, seq n a = 0 ∧ seq n b = 0) :
    ∃ d, Law (AngularTest.cost v S γ C D) d ∧ d a = 0 ∧ d b = 0 ∧ ∃ x ∈ arc, d x ≠ 0 := by
  obtain ⟨d,σ,hd,hσ,ht⟩ := extract (fun n => (hs n).circ) (fun n => (hs n).angular)
    ha (fun n => (hz n).1)
  have hu := hh.comp hσ.tendsto_atTop
  exact ⟨d,law (fun n => hs (σ n)) hu ht hd,stays ht ha (fun n => (hz (σ n)).1),
    stays ht hb (fun n => (hz (σ n)).2),
    nonzero hu ht hd (fun n => (hs (σ n)).circ) (fun n => (hs (σ n)).unit)⟩

end Corner.AngularLimit
