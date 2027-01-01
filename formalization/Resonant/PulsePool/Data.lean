module
public import Resonant.PulseEntry.Result
public import Resonant.PulseRefs.Reduction

@[expose] public noncomputable section
namespace Corner.PulsePool
open Set Filter Topology Metric PulseEntry PulseFlat PulseBase PulseIter RefBuild PulseBatch
open PulseMatch Annulus Physical Outside
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {N n k i j l : ℕ} {d a e : Data N} {ν : Normal} {D E' K : Set (E N)}
  {x y : E N} {r s t h γ c b A B C : ℝ} {p : Pulses N} {g : Field N} {U : Family N}
  {Y : Set (Field N)} {e₀ : PulseFlat.Index}

abbrev atLine (d : Data N) (p : Pulses N) := datum d (PulseFlat.base p) (PulseFlat.tangent p)

lemma coord (ha : a ∈ wide p d) :
    ∃ z, atLine d p z 0 = a := by
  obtain ⟨u,hu,rfl⟩ := ha
  refine ⟨(⟨u,hu⟩,⟨u,hu⟩),?_⟩
  simp only [atLine,datum,zero_smul,add_zero]
  rfl

lemma coords (ha : a ∈ wide p d) (hg : g ∈ directions p d) :
    ∃ z, ∀ t, vary a g t = atLine d p z t := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨w,hw,rfl⟩ := hg
  refine ⟨(⟨u,hu⟩,⟨w,hw⟩),fun t => ?_⟩
  simp only [vary,twice,atLine,datum,PulseFlat.base,PulseFlat.tangent,final_mean,add_sub_cancel_left,
    Data.mean,add_assoc]

lemma line_field (ha : a ∈ wide p d) {F : Data N → Field N} {M : Field N → ℝ}
    (he : ∀ z, LineField d K (fun t => F (atLine d p z t)) M b) :
    AlongField a (directions p d) K F M b := by
  obtain ⟨z,hz⟩ := coord ha
  have h₀ := he z
  refine ⟨hz ▸ h₀.1,hz ▸ h₀.2.1,fun g hg => ?_⟩
  obtain ⟨w,hw⟩ := coords ha hg
  simp only [hw]
  have ht := he w
  rw [← hz]
  exact (ht.mean _).2.2

lemma line_value (ha : a ∈ wide p d) {F : Data N → ℝ}
    (he : ∀ z, LineValue (fun t => F (atLine d p z t)) b) :
    Along a (directions p d) F b := by
  obtain ⟨z,hz⟩ := coord ha
  refine ⟨hz ▸ (he z).1,fun g hg => ?_⟩
  obtain ⟨w,hw⟩ := coords ha hg
  simp only [hw]
  exact (he w).2

structure Book (ν : Normal) (d : Data N) (p : Pulses N) where
  L : Layout d
  A : Coeff N
  B : Coeff N
  η : Line
  K : Set (E N)
  U : Set (E N) → Family N
  X : Set (E N) → Field N → Family N
  strip : K ⊆ d.strip
  each : ∀ D, Label d D → Piece ν d D L (profile L.T A B D) η K
    (PulseFlat.base p) (PulseFlat.tangent p) (U D) (X D)

lemma create (hv : Calibrated ν) (hd : Geometry d) (hl : Label d D) (hr : r < d.r₀)
    (hf : PulseFamily d D U γ r Y p) (ht : Terms p) : Nonempty (Book ν d p) := by
  obtain ⟨L,A,B,η,u,hu⟩ := PulseBase.common hd hv
  obtain ⟨hp,hq⟩ := PulseFlat.pool hd hl hr hf ht
  have he (D) : ∃ X, Label d D → Piece ν d D L (profile L.T A B D) η (slab d r)
      (PulseFlat.base p) (PulseFlat.tangent p) (u D) X := by
    by_cases hl : Label d D
    · obtain ⟨X,hX⟩ := make hd hl (hu _ hl) (slab_zone hd hr _) hp hq
      exact ⟨X,fun _ => hX⟩
    exact ⟨0,fun h => False.elim (hl h)⟩
  choose X hX using he
  exact ⟨L,A,B,η,slab d r,u,X,slab_strip hd hr,hX⟩

namespace Book
variable (R : Book ν d p)

def refs : Refs N := fun a D => trial (R.U D) (R.X D) (a.p-d.p)

def jets : Jets N := fun _ D => central R.L.T (profile R.L.T R.A R.B D)

lemma line (D : Set (E N)) (z : PulseFlat.Index) (t : ℝ) :
    R.refs (atLine d p z t) D = path (PulseFlat.base p) (PulseFlat.tangent p) (trial (R.U D) (R.X D)) z t := by
  simp only [refs,atLine,datum,Data.mean,add_sub_cancel_left,path]

end Book


end Corner.PulsePool
