module
public import Resonant.Shore.Separation

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}
open Outside
variable {T : Collar d} {L : ∀ i, Collar (B i)} {u : ℕ → ℝ}


def chart (T : Collar d) (x : E N) := (T.π x,-T.ρ x)

lemma chart_smooth (hx : x ∈ region T) : ContDiffAt ℝ ∞ (chart T) x :=
  ((T.local_info _ hx).2.2.1).prodMk (coord_smooth T _ hx).neg

lemma chart_eq (hx : x ∈ region T) : frame d.q ∘ chart T =ᶠ[𝓝 x] planeL N := by
  filter_upwards [(region_open T).eventually_mem hx] with y hy
  have he := (T.local_info y hy).2.2.2.2.1
  have hi : into d.q (T.π y) = -d.normal (T.π y) := rfl
  exact Prod.ext (show T.π y + -T.ρ y • into d.q (T.π y) = y by
    rw [hi,neg_smul,smul_neg,neg_neg]; exact he.symm) (foot_mem hy).2

lemma gap_nz (hd : Geometry d) (hy : y ∈ d.surface) :
    gradient d.q y ≠ 0 := norm_pos_iff.mp (hd.positive _ hy)

lemma chart_inv (hd : Geometry d) (hx : x ∈ region T) :
    (fderiv ℝ (frame d.q) (chart T x)).IsInvertible :=
  frame_invertible (gap_nz hd (foot_mem hx)) (hd.gap_smooth _ (foot_mem hx).1)
    (chart_smooth hx) (chart_eq hx)

lemma chart_tracks (M : Motion atTop B d P Q)
    (hx : ∀ i, X i ∈ region (L i)) (hx' : x ∈ region T)
    (hp : Tendsto (fun i => (L i).π (X i)) atTop (𝓝 (T.π x)))
    (hr : Tendsto (fun i => (L i).ρ (X i)) atTop (𝓝 (T.ρ x))) (k : ℕ) :
    Tracks atTop X x k (fun i => chart (L i)) (chart T) := by
  have hg := Roam.track_gap M (a := fun i => (L i).π (X i))
    (.of_forall fun i => (foot_mem (hx i)).1) hp (foot_mem hx').1 (k+1)
  exact implicit_tracks (hp.prodMk_nhds hr.neg)
    (.of_forall fun i => chart_smooth (hx i)) (chart_smooth hx')
    (.of_forall fun i => chart_eq (hx i)) (chart_eq hx') (chart_inv M.limit hx')
    (frame_tracks hp hr.neg hg (gap_nz M.limit (foot_mem hx')))

structure Path (M : Motion atTop B d P Q) (L : ∀ i, Collar (B i)) (T : Collar d)
    (X : ℕ → E N) (x : E N) : Prop where
  local_mem : ∀ i, X i ∈ region (L i)
  limit_mem : x ∈ region T
  foot : Tendsto (fun i => (L i).π (X i)) atTop (𝓝 (T.π x))
  length : Tendsto (fun i => (L i).ρ (X i)) atTop (𝓝 (T.ρ x))

namespace Path
variable {M : Motion atTop B d P Q} (H : Path M L T X x)
include H

lemma point (k : ℕ) : Tracks atTop X x k (fun i => (L i).π) T.π :=
  (chart_tracks M H.local_mem H.limit_mem H.foot H.length k).map contDiff_fst

lemma signed (k : ℕ) : Tracks atTop X x k (fun i => (L i).ρ) T.ρ := by
  have h := (chart_tracks M H.local_mem H.limit_mem H.foot H.length k).map
    (v := fun z : E N × ℝ => -z.2) contDiff_snd.neg
  simpa [Function.comp_def,chart] using h

lemma normal (k : ℕ) :
    Tracks atTop X x k (fun i => (B i).normal ∘ (L i).π) (d.normal ∘ T.π) :=
  (Roam.track_normal M (.of_forall fun i => foot_mem (H.local_mem i)) H.foot
    (foot_mem H.limit_mem) k).comp (H.point k)

lemma tend : Tendsto X atTop (𝓝 x) := by
  have ht := H.foot.add (H.length.smul (H.normal 0).value)
  rw [show T.π x + T.ρ x • (d.normal ∘ T.π) x = x from
    (T.local_info _ H.limit_mem).2.2.2.2.1.symm] at ht
  exact ht.congr' (.of_forall fun i => ((L i).local_info _ (H.local_mem i)).2.2.2.2.1.symm)

end Path

end Corner.Shore
