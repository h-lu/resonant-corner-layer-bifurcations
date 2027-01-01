module
public import Resonant.Band.Short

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


variable {d : Data 2} {D : Set (Corner.E 2)} {U : Family 2}

def actual (M : Cylinder) (d : Data 2) (U : Family 2) (q : Point) :=
  Corner.Z d U q.h (d.atR (M.γ q.p.2) (q.h * stretch M q))

lemma on_plane (hd : Geometry d) (hs : Label d D) (hm : PlaneModel v d D M)
    (q : Point) :
    W₀ v d d.surface (M.γ q.p.2) (stretch M q) = v.lower q.p.1 / M.a q.p.2 ^ 2 := by
  have hx : M.γ q.p.2 ∈ d.surface := hs.1 (hm.2.2.2.1 ▸ mem_range_self _)
  have hp := hd.2.2.2.2.2.2.2.1 _ hx
  rw [W₀,ite_eq_left ⟨⟨_,hx⟩,Or.inl rfl⟩,stretch,(hm.2.2.2.2.1 _).2]
  exact leading hp

lemma reference_diff (hd : Geometry d) (hs : Label d D) (hm : PlaneModel v d D M)
    (hu : Reference v d d.surface U) :
    (fun q => actual M d U q - 2*(v.lower q.p.1 / M.a q.p.2 ^ 2)) =O[limit] T := by
  obtain ⟨Y,hY⟩ := hu.2.2.2.1
  obtain ⟨C,hC,hb⟩ := hY.2.2.2 0 0 0 0
  have H := frame hm.1
  have he : (fun q => q.h * (1+stretch M q^2)) =O[limit] T :=
    (isBigO_refl Point.h limit).mul (stretched H)
  refine IsBigO.trans ?_ he
  apply IsBigO.of_bound C
  filter_upwards [tend.eventually hb,fit H,pos] with q hh ht hp
  have hx : M.γ q.p.2 ∈ d.surface := hs.1 (hm.2.2.2.1 ▸ mem_range_self _)
  have hi := hh _ hx _ ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0 < q.h * (1+stretch M q^2) by positivity),← mul_assoc,
    ← on_plane hd hs hm q,← hY.1 _ hx]
  simpa only [actual,covNorm,cov,iteratedDeriv_zero,logD,Real.exp_zero,mul_one,
    Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs,Nat.zero_add,pow_one,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+stretch M q^2),jetError,
    Finset.range_one,Finset.sum_singleton,pow_zero,one_mul] using hi


end Corner.Band
