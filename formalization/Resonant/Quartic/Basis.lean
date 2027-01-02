module
public import Resonant.Quartic.Change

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


lemma select (hs : MeridianSpectrum v M h m) (hn : 0 < n)
    (ho : ∀ σ, COrdered v M h m (modeIndex n σ) (L h n m σ)) :
    ∃ e d, Duo e d ∧ CMode v M h m (L h n m false) e ∧ CMode v M h m (L h n m true) d := by
  obtain ⟨a,f,_,_,ha,hf,_⟩ := hs.1
  have he (σ : Bool) : CMode v M h m (L h n m σ) (f (modeIndex n σ - 1)) := by
    obtain ⟨he,hu⟩ := ha (modeIndex n σ - 1)
    rw [Nat.sub_add_cancel (Azimuth.index_pos ..)] at hu
    rw [Azimuth.unique (ho _) hu]
    exact he
  refine ⟨_,_,⟨(he false).1,(he true).1,(he false).2.1,(he true).2.1,hf _ _ ?_⟩,he false,he true⟩
  simp [modeIndex,hn.ne']
  omega

lemma solve (D : Realization v M h m) (hr : Meridian.Regular D.prob)
    (hf : rapidWave f) (hz : ∀ e, CMode v M h m 0 e → bracket e f = 0) :
    ∃ u, Solves v M h m f u := by
  have hs : ∀ z, D.prob.Eigen 0 z → ⟪J D.scale.A z,rep f⟫_ℂ = 0 := by
    intro z he
    by_cases h : z = 0
    · rw [h,map_zero,inner_zero_left]
    obtain ⟨g,hg,hz'⟩ := D.of_nonzero hr he h
    have ht := hz'.val.scalar (read (Meridian.mem hf))
    change _ = (period:ℂ)*bracket g f at ht
    rw [hz g hg,mul_zero,Meridian.normalize,map_smul,inner_smul_left] at ht
    have hp := Meridian.norm_pos h
    have ht' := Real.sqrt_pos.mpr Meridian.positive
    exact (mul_eq_zero.mp ht).resolve_left (by simp [hp.ne',ht'.ne'])
  obtain ⟨z,hz'⟩ := (D.prob.solve_iff _).mpr hs
  obtain ⟨u,hu,hrep⟩ := hr.solve hf hz'
  rw [lift_ext (S := D.scale) hu hrep] at hz'
  have ho := (D.solve (lifted D.scale hu) (Meridian.mem hf)).mpr hz'
  exact ⟨u,hu,fun _ hw => ho.2 _ (domain hw)⟩


end Corner.Quartic
