module
public import Resonant.Flux.Rows

@[expose] public noncomputable section
namespace Corner.Flux
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}


def divWave (h : ℝ) (G : Axis → Wave) : Wave :=
  fun z x => G 0 z x - dz (G 1) z x - (h:ℂ)*dx (G 2) z x

def divVector (h : ℝ) (G : Axis → Wave) : H :=
  rep (G 0) - rep (dz (G 1)) - (h:ℂ) • rep (dx (G 2))

lemma div_rep (hg : ∀ i, rapidWave (G i)) (h : ℝ) :
    Rep (divVector h G) (divWave h G) :=
  ((read (Meridian.mem (hg 0))).sub (read (Meridian.mem (dz_rapid (hg 1))))).sub
    ((read (Meridian.mem (dx_rapid (hg 2)))).smul _)

lemma div_pair (hg : ∀ i, rapidWave (G i)) (h : ℝ) (s : graph S.A) :
    evaluate h s (fun i => rep (G i)) = ⟪J S.A s,divVector h G⟫_ℂ := by
  rw [evaluate,show ∀ f : Axis → ℂ, ∑ i, f i = f 0 + f 1 + f 2 from Fin.sum_univ_three]
  change ((1:ℝ):ℂ)*⟪J S.A s,rep (G 0)⟫_ℂ + ((1:ℝ):ℂ)*⟪Meridian.Z S.A s,rep (G 1)⟫_ℂ +
    (h:ℂ)*⟪X S.A s,rep (G 2)⟫_ℂ = _
  rw [(parts s (hg 1)).1,(parts s (hg 2)).2,divVector,
    inner_sub_right,inner_sub_right,inner_smul_right,Complex.ofReal_one]
  ring

def remainder (M : Cylinder) (h : ℝ) (r : graph S.A) (G : Axis → Wave) (i : Axis) :=
  rowVector M h r i - (h:ℂ) • rep (G i)

lemma remainder_rep (hd : Valid M h) (hu : rapidWave u)
    (hg : ∀ i, rapidWave (G i)) (i : Axis) :
    Rep (remainder M h (Meridian.lift S hu) G i)
      (rowWave S M h u i - (h:ℂ) • G i) :=
  (row_rep hd hu i).sub ((read (Meridian.mem (hg i))).smul _)

def total (v : Normal) (M : Cylinder) (h t a : ℝ) (u : Wave) (G : Axis → Wave) : Wave :=
  flatWave v M h a u + ((t:ℂ)*h) • divWave h G

lemma split (hv : Calibrated v) (hs : S.L.potential = v.lower) (hd : Valid M h)
    (hu : rapidWave u) (hg : ∀ i, rapidWave (G i)) (t a : ℝ) (s : graph S.A) :
    ⟪s,Duo.defect (Rungs.family S M h t 0) a (Meridian.lift S hu)⟫_ℂ =
      ⟪J S.A s,rep (total v M h t a u G)⟫_ℂ +
      (t:ℂ)*evaluate h s (remainder M h (Meridian.lift S hu) G) := by
  have ht : Rep (flatVector v M h a u + ((t:ℂ)*h) • divVector h G) (total v M h t a u G) :=
    (flat_rep hv hu _ _ _).add ((div_rep hg _).smul _)
  rw [defect_pair hv hs hu,row_pair _ _ M hd.hp,← ht.val,
    inner_add_right,inner_smul_right,← div_pair hg]
  simp only [evaluate,remainder,inner_sub_right,inner_smul_right,mul_sub,Finset.sum_sub_distrib]
  rw [show (∑ i, (FlatForm.wt h i:ℂ) * ((h:ℂ)*⟪slot S i s,rep (G i)⟫_ℂ)) =
      (h:ℂ) * ∑ i, (FlatForm.wt h i:ℂ) * ⟪slot S i s,rep (G i)⟫_ℂ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..]
  ring


end Corner.Flux
