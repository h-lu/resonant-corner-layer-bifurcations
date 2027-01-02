module
public import Resonant.Band.Restore

@[expose] public noncomputable section
namespace Corner.Band
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


lemma Tube.masked (hv : Calibrated v) (H : Strip.Frame M) (ht : Tube v M) (i j : Axis) :
    (fun q => switch M q.h q.p.1 * change v M q i j) =O[limit] T :=
  ((cutoff H).mul (ht.change_bound hv H i j)).congr_right (fun _ => one_mul _)

lemma Tube.entries (hv : Calibrated v) (hm : ModelSmooth M) (ht : Tube v M)
    (hs : S.L.potential = v.lower) (i j : Axis) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p, |Strip.correction S M h i j p| ≤
      C * rate h * wt h i * wt h j := by
  obtain ⟨C,hC,hb⟩ := (ht.masked hv (frame hm) i j).exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [valid hm,freq.mp hb.bound] with h hd he p
  have hi := wt_nonneg hd.hp.le i
  have hj := wt_nonneg hd.hp.le j
  have hh := rate_pos hd.hp
  by_cases hp : InBand h p
  · let q : Point := ⟨h,p,hp⟩
    have hu : |switch M h p.1 * change v M q i j| ≤ C*|rate h| := he p hp
    rw [abs_of_pos hh] at hu
    rw [restore hs M q,abs_mul,abs_mul,abs_of_nonneg hi,abs_of_nonneg hj]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hi) hj
  · rw [Strip.correction,mask,hd.off (le_of_not_ge hp),zero_mul,abs_zero]
    positivity

theorem Tube.small (hv : Calibrated v) (hm : ModelSmooth M) (ht : Tube v M)
    (hs : S.L.potential = v.lower) : FlatForm.Small S M := by
  choose C hC hbound using ht.entries hv hm hs
  obtain ⟨B,hB⟩ := (Set.finite_range (Function.uncurry C)).bddAbove
  have hb (i j : Axis) : C i j ≤ B := hB (mem_range_self (f := Function.uncurry C) (i,j))
  have hp := (hC 0 0).trans_le (hb 0 0)
  refine ⟨B,hp,?_⟩
  filter_upwards [valid hm,eventually_all.mpr (fun i => eventually_all.mpr (hbound i))]
    with h hd he
  have hr := rate_pos hd.hp
  refine ⟨(mul_pos hp hr).le,fun i j p => (he i j p).trans ?_⟩
  have hi := wt_nonneg hd.hp.le i
  have hj := wt_nonneg hd.hp.le j
  gcongr
  exact hb i j

theorem Tube.stable (hv : Calibrated v) (hm : ModelSmooth M) (ht : Tube v M) :
    ∃ R, ∀ᶠ h in 𝓝[>] (0:ℝ), Trial.Stable v M h R := by
  obtain ⟨S,hs⟩ := scale hv.lower
  exact ⟨_,(ht.small hv hm hs).stable hm hs⟩


end Corner.Band
