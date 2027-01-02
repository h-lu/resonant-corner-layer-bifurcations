module
public import Resonant.OneSided.Integral
public import Resonant.OneSided.Small
public import Resonant.Recurrence.Recovery
public import Resonant.Common.Series

@[expose] public noncomputable section
namespace Corner.Density
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t H₀ C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}
open Common Crossing RankOne Isolate Recurrence
variable {G : Stage B} {F : Series B v₀ D H L A} {R : Regime ι} {S : ι → Stage B} {K : ℝ}


def signal (G : Stage B) (g : Field N) (h : ℝ) :=
  pair B (G.vec h) (currentProfile G h * sample B g)

def Suitable (D : Set (E N)) (r h : ℝ) (G : Stage B) (g : Field N) :=
  OneSided.Probe B.d D r h g ∧ h^(2*N+3) ≤ signal G g h

lemma profile_real (he : G.atTime h) :
    Realizes B (Z G.base.d G.ref h) (currentProfile G h) := by
  intro x
  have ht : G.ref h x = G.refValue h x := LogBounds.ref_real he x
  rw [currentProfile,ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,Z,ht]
  change 2 * (_ - G.mean x) / h = _
  ring

lemma suitable (hf : G.frame h a b) (hs : h ≤ omega N / (2:ℝ)^N)
    (hm : Mode G.base.d h (G.ref h) (G.val h) φ) (hu : Realizes B φ (G.vec h))
    (hp : OneSided.Patch G.base.d D G.ref r h φ) :
    ∃ g, Suitable D r h G g := by
  have hz : ContinuousOn (Z G.base.d G.ref h) G.base.d.closed := by
    exact (continuousOn_const.mul ((classical_cont hf.margin.reg.field).sub
      (fun _ hx => (G.base.ok.mean_smooth _ hx).continuousAt.continuousWithinAt))).div_const _
  obtain ⟨g,hg,he⟩ := hp.response G.base.ok hf.margin.reg.pos hs hz (classical_cont hm.1)
  refine ⟨g,⟨hg.shape,hg.support⟩,he.trans_eq ?_⟩
  apply Eq.symm
  apply pair_rep hu
  intro x
  have ht : Realizes B g (sample B g) := read_sample B hg.smooth.continuous.continuousOn
  rw [Pi.mul_apply,ContinuousMap.mul_apply,profile_real (G := G) hf.margin.reg x,ht x]


abbrev atIndex (F : Series B v₀ D H L A) (i : ℕ) : Stage B := stage (F,i)

theorem available (hv : Calibrated v₀) (hD : Label B.d D) (hh : Down H) (hr : 0 < r)
    (F : Series B v₀ D H L A) :
    ∀ᶠ i in atTop, ∃ g, Suitable D r (H i) (atIndex F i) g := by
  obtain ⟨s,hs⟩ := (common_frame B hv hD hh L A).exists
  have he : ∀ᶠ i in atTop, (atIndex F i).frame (H i) (H i^L) (H i^A) := by
    filter_upwards [hs F] with i h
    have hw := h 0 (by simpa using Real.rpow_nonneg (hh.1 i).le s)
    rw [time_zero] at hw
    exact hw
  have hm : ∀ᶠ i in atTop, ∃ φ, Mode F.base.d (H i) (F.U (H i)) ((atIndex F i).val (H i)) φ ∧
      Realizes B φ ((atIndex F i).vec (H i)) := by
    filter_upwards [he] with i hi
    exact hi.margin.reg.realize hi.unit.fixed hi.unit.norm
  obtain ⟨ψ,hψ⟩ := select_eventually hm
  have ht : Tendsto (fun i => (atIndex F i).val (H i)) atTop (𝓝 0) :=
    flat_zero (flat_centers hh F.start)
  have hp := OneSided.patches F.base.ok hv (D := D) hD F.ref hr (down hh) ht
    (ψ := ψ) (hψ.mono fun i h => h.1)
  filter_upwards [he,hψ,hp,hh.2.2.eventually (Iic_mem_nhds
    (div_pos (omega_pos N) (show (0:ℝ) < 2^N by positivity)))] with i hi hm hp hs
  exact suitable hi hs hm.1 hm.2 hp

def probe (D : Set (E N)) (r h : ℝ) (G : Stage B) : Field N :=
  if hex : ∃ g, Suitable D r h G g then hex.choose else 0

abbrev bumpAt (r : ℝ) (j : Batch B v₀ D H L A) := probe D r (H j.2) (stage j)

theorem good (B : Base N) (hv : Calibrated v₀) (hD : Label B.d D) (hh : Down H)
    (hr : 0 < r) (L A : ℝ) :
    ∀ᶠ j in (batch B v₀ D hh L A).l, Suitable D r (H j.2) (stage j) (bumpAt r j) := by
  apply each_iff.mpr
  intro F
  filter_upwards [available hv hD hh hr F] with i hi
  exact show Suitable D r (H i) (atIndex F i) (probe D r (H i) (atIndex F i)) from by
    rw [probe,dite_eq_left hi]
    exact hi.choose_spec

end Corner.Density
