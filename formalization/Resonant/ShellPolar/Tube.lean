module
public import Resonant.ShellPolar.Jacobian

@[expose] public noncomputable section
namespace Corner.ShellPolar
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}

def full (hN : 2 ≤ N) : Collar (shell N) := by
  refine ⟨1/2,show (1:ℝ)/5 < 1/2 by norm_num,
    (fun x => ‖x‖ - 1),direction,?_,?_⟩
  · rw [surface]
    intro x hx
    have hd : |‖x‖-1| ≤ infDist x (sphere N) := by
      rw [le_infDist (unit_connected hN).nonempty]
      intro y hy
      simpa only [dist_eq_norm,unit_iff.mp hy] using abs_norm_sub_norm_le x y
    obtain ⟨hl,hu⟩ := abs_lt.mp (hd.trans_lt hx)
    have hn : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hs : ContDiffAt ℝ ∞ (fun y : E N => ‖y‖) x := contDiffAt_id.norm ℝ hn
    refine ⟨⟨by linarith,by linarith⟩,hs.sub contDiffAt_const,
      (hs.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id,direction_mem hn,?_,
      hd.antisymm ((infDist_le_dist_of_mem (direction_mem hn)).trans_eq (radial_dist hn)),
      fun y hy he => unique_foot hn hy he,Iff.rfl⟩
    rw [atR (direction_mem hn),add_sub_cancel,radial hn]
  · rw [surface]
    intro z hz t ht
    obtain ⟨he,hf⟩ := radial_tube hz (show -1 < t by linarith [(abs_lt.mp ht).1])
    exact ⟨by rw [he]; ring,hf⟩


abbrev spanR := Ioo (-(1/2):ℝ) (1/2)
abbrev spanC := Icc (-(1/2):ℝ) (1/2)

lemma in_shell (hx : x ∈ (shell N).Ω) : x ∈ (shell N).tube (sphere N) spanR := by
  obtain ⟨hl,hr⟩ := hx
  have h₁ : x ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨direction x,direction_mem h₁,‖x‖-1,⟨by linarith,by linarith⟩,?_⟩
  rw [atR (direction_mem h₁),add_sub_cancel,radial h₁]

lemma open_shell : (shell N).tube (sphere N) spanR = (shell N).Ω := by
  refine Subset.antisymm ?_ fun _ => in_shell
  rintro _ ⟨y,hy,t,⟨hl,hr⟩,rfl⟩
  have he := (radial_tube hy (by linarith : -1 < t)).1
  exact ⟨by linarith,by linarith⟩

lemma closed_mem (hy : y ∈ sphere N) (ht : t ∈ spanC) :
    (shell N).atR y t ∈ (shell N).closed := by
  have hm : MapsTo ((shell N).atR y) spanR (shell N).Ω := by
    rw [← open_shell]
    exact fun s hs => ⟨y,hy,s,hs,rfl⟩
  have hc : Continuous ((shell N).atR y) := continuous_const.add (continuous_id.smul continuous_const)
  have ht' : t ∈ closure spanR := by
    rw [spanR,closure_Ioo (by norm_num : (-(1/2):ℝ) ≠ 1/2)]
    exact ht
  exact hm.closure hc ht'

lemma closed_shell : (shell N).tube (sphere N) spanC = (shell N).closed := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y,hy,t,ht,rfl⟩
    exact closed_mem hy ht
  intro x hx
  obtain ⟨hl,hr⟩ := closed_bounds hx
  have h₁ := closed_ne hx
  refine ⟨direction x,direction_mem h₁,‖x‖-1,⟨by linarith,by linarith⟩,?_⟩
  rw [atR (direction_mem h₁),add_sub_cancel,radial h₁]

end Corner.ShellPolar
