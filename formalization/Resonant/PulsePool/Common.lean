module
public import Resonant.PulsePool.Finite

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
variable (R : Book ν d p)

lemma Book.regular (hd : Geometry d) :
    CommonRegularity (wide p d) (fun _ => directions p d) R.refs R.jets := by
  have he := all_labels hd fun D hD => ((R.each D hD).regular.and (R.each D hD).joint)
  filter_upwards [he] with h hh a ha D hl
  obtain ⟨z,hz⟩ := coord ha
  have hD : Label d D := by rw [← hz] at hl; exact hl
  obtain ⟨h₁,h₂⟩ := hh D hD
  constructor
  · rw [← hz,R.line]
    exact h₁ z 0
  intro g hg t _
  obtain ⟨w,hw⟩ := coords ha hg
  dsimp only
  simp only [hw,R.line]
  have hs : a.closed = d.closed := by rw [← hz]; rfl
  have hu : a.surface = d.surface := by rw [← hz]; rfl
  rw [hs,hu]
  refine ⟨h₁ w t,h₂ w t,fun l y hy s => ?_⟩
  have ht := (R.each D hD).prep.tube.central_smooth hd l hy s
  exact ht.comp (f := fun z : (ℝ × E N) × ℝ => (z.1.2,z.2)) ((t,y),s)
    (contDiffAt_fst.snd.prodMk contDiffAt_snd)

lemma Book.common (hv : Calibrated ν) (hd : Geometry d) :
    CommonReferences ν (wide p d) (fun _ => directions p d) R.refs R.jets R.η R.L.χb R.L.b := by
  refine ⟨R.regular hd,?_,?_⟩
  · intro a ha D hD
    obtain ⟨z,rfl⟩ := coord ha
    rw [R.line]
    have hu := R.each D hD
    exact ⟨hu.reference hv R.strip z,hu.expansion z,hu.composite hv R.strip z⟩
  intro a ha e he D F hD hF y hy hEF _ _ i s
  obtain ⟨z,rfl⟩ := coord ha
  obtain ⟨w,rfl⟩ := coord he
  exact congrFun (central_eq (d := d) hd hD hF R.L.T R.A R.B hy.1 hEF i) s


end Corner.PulsePool
