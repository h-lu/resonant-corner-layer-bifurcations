module
public import Resonant.Quartic.Momentum

@[expose] public noncomputable section
namespace Corner.Quartic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}


lemma all_close (hh : 0 < h) (hc : margin v M*h ≤ c) (hC : C*h ≤ margin v M)
    (hl : LevelLaw v M L c C h) (hu : |L h n 0 σ| ≤ margin v M*h) :
    |waveCompare v M h n 0| ≤ 2*(margin v M*h) := by
  have hb := hl.2.2 n 0 (zero_near (hu.trans hc)) σ
  rw [abs_le] at hb hu ⊢
  constructor <;> linarith only [hb.1,hb.2,hu.1,hu.2,mul_le_mul_of_nonneg_right hC hh.le]

theorem isolate (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, 0 < n → (∀ σ, |L h n 0 σ| ≤ margin v M*h) →
      Isolated v M L h (margin v M*h) n 0 (ψ h n 0) := by
  have hp := margin_pos hv.a_pos hm
  obtain ⟨c,hc,C,hC,ε,hε,p,_,he,_⟩ := hw.2.2
  filter_upwards [Strip.valid hm,Azimuth.exact_levels hv hm hw.1,active hc hε hp,
    active hp hε hC,momentum hv.a_pos hm hw hp] with h hd ht hh hC' hs n hn hu
  obtain ⟨hl,hs'⟩ := he h hh.1
  obtain ⟨h₁,h₂⟩ := hs n false (hu false)
  have hm' := hs' n 0 (zero_near ((hu false).trans hh.2.2)) h₂
  have hr := mul_pos hp hh.1.1
  refine ⟨hv,hd,hn,hl.1 n 0,hm'.1,hr,fun a e he => ?_⟩
  obtain ⟨i,σ,rfl⟩ := ht.covers _ _ _ he
  by_cases hne : i = n
  · subst i
    exact .inr ⟨σ,rfl⟩
  refine .inl (le_of_not_gt fun hi => ?_)
  have hv₁ := all_close hh.1.1 hh.2.2 hC'.2.2 hl hi.le
  have hv₂ := all_close hh.1.1 hh.2.2 hC'.2.2 hl (hu false)
  have ht' := (compare_gap hh.1.1 hm h₁ hne).trans ((abs_sub ..).trans (add_le_add hv₁ hv₂))
  linarith only [ht',hr]


end Corner.Quartic
