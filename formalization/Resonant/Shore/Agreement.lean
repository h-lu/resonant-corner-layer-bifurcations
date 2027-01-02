module
public import Resonant.Shore.Identical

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


namespace Twin
variable (h : Twin d e y) (T : Collar d) (U : Collar e)
include h

lemma radial_normal : Identical y (d.normal ∘ T.π) (e.normal ∘ U.π) := by
  apply Identical.comp _ (h.point T U)
  rw [(U.base h.right h.snd).2]
  exact h.normal

lemma segment (ht : Tendsto u atTop (𝓝 s)) (k : ℕ) :
    Tracks atTop (fun _ : ℕ => y) y k (fun i x => integrand T (x,u i))
      (fun x => integrand U (x,s)) := by
  let F (i) (x : E N) := d.atR (T.π x) (u i*T.ρ x)
  let f (x : E N) := e.atR (U.π x) (s*U.ρ x)
  have hv : Tracks atTop (fun _ => y) y k F f := by
    have hr := (constant ht k).mul (h.signed T U k)
    have hn := (hr.pair (h.radial_normal T U k)).map (v := fun z : ℝ × E N => z.1 • z.2)
      (contDiff_fst.smul contDiff_snd)
    exact ((h.point T U k).pair hn).map (v := fun z : E N × E N => z.1 + z.2)
      (contDiff_fst.add contDiff_snd)
  have hq : Tracks atTop (fun i => F i y) (f y) (k+1) (fun _ => d.q) e.q := by
    simp only [F,f,Data.atR,(T.base h.left h.fst).1,(T.base h.left h.fst).2,
      (U.base h.right h.snd).1,(U.base h.right h.snd).2,mul_zero,zero_smul,add_zero]
    exact h.gap_jets _
  exact (hq.diff.comp hv).apply (h.radial_normal T U k)

lemma ratios : Identical y (ratio T) (ratio U) := by
  have hl : y ∈ region T := (T.near h.left h.fst).self_of_nhds
  have hr : y ∈ region U := (U.near h.right h.snd).self_of_nhds
  rw [ratio_eq,ratio_eq]
  intro k
  exact mean_tracks (G := fun _ => integrand T)
    (fun _ => integrand_smooth h.left hl) (integrand_smooth h.right hr)
    fun {_} _ {_ _} _ _ ht => h.segment T U ht k

lemma scale : Identical y (cubeScale T) (cubeScale U) := by
  have hr : y ∈ region U := (U.near h.right h.snd).self_of_nhds
  exact (h.ratios T U).post (H := fun z : ℝ => z^(1/3:ℝ))
    (contDiffAt_id.rpow_const_of_ne ((ratio_pos h.right U).2 _ hr).ne')

lemma lap : Identical y (Lap d.p) (Lap e.p) :=
  identical (lap_smooth h.left.mean_smooth _ h.fst.1)
    (lap_smooth h.right.mean_smooth _ h.snd.1) h.mean

lemma rays : Identical (y,0) T.X U.X := by
  have hp : Identical (y,(0:ℝ)) (T.π ∘ Prod.fst) (U.π ∘ Prod.fst) :=
    (h.point T U).comp (.refl contDiffAt_fst)
  have hn : Identical (y,(0:ℝ)) ((d.normal ∘ T.π) ∘ Prod.fst) ((e.normal ∘ U.π) ∘ Prod.fst) :=
    (h.radial_normal T U).comp (.refl contDiffAt_fst)
  have hs : Identical (y,(0:ℝ)) Prod.snd Prod.snd := .refl contDiffAt_snd
  exact (hp.pair (hs.pair hn)).post (H := fun z : E N × ℝ × E N => z.1 + z.2.1 • z.2.2)
    (contDiffAt_fst.add (contDiffAt_snd.fst.smul contDiffAt_snd.snd))

end Twin


end Corner.Shore
