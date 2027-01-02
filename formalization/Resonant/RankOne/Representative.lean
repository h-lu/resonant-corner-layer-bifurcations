module
public import Resonant.RankOne.Patch
public import Resonant.Smooth.PanelAmbient

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


variable {O : Opens ℝ} {J : Opens (ℝ × ℝ)}
open Up

lemma Patch.panel (hs : Patch B U i O a b ε) (ht : MapsTo Prod.fst (J : Set (ℝ × ℝ)) O)
    (hg : ∀ z ∈ J, Valid B U i z.1 s z.2) (n : ℕ) : Panel J B n (whole B U i s) := by
  have hf (z) (hz : z ∈ J) := hs.joint (ht hz) (hg z hz)
  have hx : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (z.1^2)⁻¹) (J : Set (ℝ × ℝ)) :=
    fun _ hz => ((contDiffAt_fst.pow 2).inv (pow_ne_zero _ (hs.times (ht hz)).1.ne')).contDiffWithinAt
  induction n with
  | zero => exact fun _ hz => (hf _ hz).1.contDiffWithinAt
  | succ n ih =>
    have hr : ContDiffOn ℝ ∞ (response B U i s) (J : Set (ℝ × ℝ)) :=
      fun _ hz => (hf _ hz).2.contDiffWithinAt
    have hv := ((hs.vec n).pullPanel contDiffOn_fst ht).smul hr
    have he := (hs.forcing n).pullPanel contDiffOn_fst ht
    have hp := (hs.coeff n).pullPanel contDiffOn_fst ht
    refine (((hp.mul ih).add ((hv.sub (he.add (ih.mul ih))).smul hx)).S).congr ?_
    intro z hz
    have hh := (hs.sectionAt (ht hz)).force (hg z hz)
    rw [Forced,sq (profile ..)] at hh
    exact hh.symm

/-- The same representative is used at interior points and on the four edges. -/
def Represents (B : Base N) (U : Family N) (i : ℕ) (s : ℝ) (W : ℝ × ℝ → Field N)
    (z : ℝ × ℝ) :=
  Realizes B (W z) (whole B U i s z) ∧
  ∀ y ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry W) (z,y)

lemma Patch.representative (hs : Patch B U i O a b ε) {K : Set (ℝ × ℝ)}
    (hk : IsCompact K) (ht : MapsTo Prod.fst K O)
    (hg : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, Valid B U i y.1 s y.2) :
    ∃ W, ∀ z ∈ K, Represents B U i s W z := by
  let J : Opens (ℝ × ℝ) := ⟨interior {z | z.1 ∈ O ∧ Valid B U i z.1 s z.2},isOpen_interior⟩
  have hm : K ⊆ J := fun z hz => mem_interior_iff_mem_nhds.mpr
    (((continuous_fst.tendsto z).eventually (O.isOpen.eventually_mem (ht hz))).and (hg z hz))
  exact panel_compact (hs.panel (J := J) (s := s) (fun _ h => (interior_subset h).1)
    (fun _ h => (interior_subset h).2)) hk hm

end Corner.RankOne
