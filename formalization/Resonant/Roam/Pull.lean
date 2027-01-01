module
public import Resonant.Roam.Slice

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}

open Flatten

namespace Slice
variable (S : Slice l P d a h y x b r s)
include S

lemma short : ∀ᶠ i in l, |h i*r i| < (P i).r₀ := by
  have ht : Tendsto (fun i => |h i*r i|) l (𝓝 0) := by
    simpa using (S.view.zero.mul S.level).abs
  exact ht.eventually_lt S.view.flow.radius S.view.flow.geom.tube.1

lemma rail_germ (n : ℕ) :
    Germ l (fun _ => 0) 0 n (fun i => rail (P i) (b i) x (h i) (r i)) (fun z => x+z) := by
  have hn := S.view.normal_zoom n
  have hv := (Zoom.Germ.const S.level).smul hn
  have hk := hv.add (Zoom.Germ.const (S.level.smul (S.view.normal)).neg)
  refine (((Zoom.Germ.const (tendsto_const_nhds (x := x))).add (Germ.id tendsto_const_nhds)).add hk).congr ?_ ?_
  · exact Eventually.of_forall fun _ => EventuallyEq.rfl
  · exact Eventually.of_forall fun _ => by simp

lemma rail_rep :
    ∀ᶠ i in l, ∀ z, (P i).atR (b i + h i • z) (h i*r i) =
      a i + h i • rail (P i) (b i) x (h i) (r i) z := by
  filter_upwards [S.rep] with i hi z
  unfold Data.atR at hi ⊢
  rw [rail,smul_add,smul_add,smul_add,smul_neg,← mul_smul,← mul_smul]
  rw [← add_assoc (a i),← add_assoc (a i),← hi]
  abel

lemma pull (ha : ∀ n, Germ l (fun i => rail (P i) (b i) x (h i) (r i) 0)
    (x+0) n (sample a h c A) f) (k : ℕ) :
    Germ l (fun _ => 0) 0 k
      (fun i z => c i * A i ((P i).atR (b i+h i • z) (h i*r i))) (fun z => f (x+z)) := by
  refine ((S.rail_germ k).follow (ha k)).congr ?_ EventuallyEq.rfl
  filter_upwards [S.rail_rep] with i hi
  exact Eventually.of_forall fun z => by dsimp only; rw [hi]; rfl

lemma scaled (ha : BoundedJets l (sample a h c A)) {U : Ultrafilter ι}
    (hu : l = U) (n : ℕ) (v : E N) :
    Tendsto (fun i => h i^n*c i*
      cov (P i) (fun w => A i ((P i).atR w (h i*r i))) n (b i) (fun _ => v)) l
      (𝓝 (dir (proj (d.normal y) v) (limF U (sample a h c A)) n x)) := by
  subst l
  have hm := S.pull (fun k => ha.germ (S.rail_germ 0).val k)
  have hp := S.view.projecting
  have ht := (ten_germ tendsto_const_nhds hp hm
    (tendsto_const_nhds (x := (fun _ : Fin n => v))) 0).val
  have he (i) :
      ten (plane (P i) (b i) (h i)) (fun z => c i*A i ((P i).atR (b i+h i • z) (h i*r i))) n
        (0,fun _ => v) =
      h i^n*c i*cov (P i) (fun w => A i ((P i).atR w (h i*r i))) n (b i) (fun _ => v) := by
    simpa only [smul_zero,add_zero,zoom] using ten_zoom (P i) (b i) 0 (h i) (c i)
      (fun w => A i ((P i).atR w (h i*r i))) n (fun _ => v)
  have h0 := diagonal (normal_norm S.view.flow.geom S.view.base) x v (limF U (sample a h c A)) n 0
  simp only [add_zero] at h0
  rw [← h0]
  exact ht.congr' (Eventually.of_forall he)
end Slice

end Corner.Roam
