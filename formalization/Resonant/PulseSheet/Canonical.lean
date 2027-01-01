module
public import Resonant.PulseSheet.Signs

@[expose] public noncomputable section
namespace Corner.PulseSheet
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Corner.Germ Corner.Separation
variable {ι : Type} {R : Regime ι} {n k i j : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ c ε b y x Y P W : ℝ}
open Turning
variable {A : Base N} {ξ : ℝ → Line} {σ : ScalarChart N} {z : E N} {r a u : ℝ}

def canonical (B : Base N) (d : Data N) (U : Family N) (σ : ScalarChart N) (H δ : ℝ) :=
  {σ with u := sheet U σ.toRealChart H (PulseRoot.back B d U σ.toRealChart H δ)}

lemma exact_graph (h : Ready B d U σ.toRealChart H L T δ β c t) (hx : |x| ≤ H^T) :
    (canonical B d U σ H δ).u t (σ.Y t x) = lift U (timeH H t) (σ.w t x) := by
  have he : PulseRoot.back B d U σ.toRealChart H δ t (σ.Y t x) = x := h.complete.left _ hx
  simp only [canonical,sheet,graph,he]

lemma minimum (h : Ready B d U σ.toRealChart H L T δ β c t) :
    Minimum d U H t (H^T) (canonical B d U σ H δ).toRealChart := by
  obtain ⟨hc,hg,hm,hr⟩ := h.slice.minimum
  refine ⟨hc,fun x hx => ?_,hm,hr⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,_⟩ := hg x hx
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,fun _ _ => congrFun (exact_graph h hx) _⟩

theorem physical (h : ∀ t ∈ timeBox H p, Ready B A.d U σ.toRealChart H L T δ β c t)
    (hh : 0 < H) (hr : H^r < H^p) {D : Set (E N)} {M : ℕ}
    (he : Turning.Slices A.d D a M 0 H r (canonical B A.d U σ H δ)) :
    ∃ j, PulseArc.PhysicalWindow A.d D U a M H L r (canonical B A.d U σ H δ) j := by
  obtain ⟨j,hj,hs⟩ := ordered h hh
  exact ⟨j,(ready h).physical hr hj he rfl rfl
    fun t ht => hs t (abs_le.mp (ht.trans hr.le))⟩


end Corner.PulseSheet
