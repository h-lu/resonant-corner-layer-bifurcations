module
public import Resonant.ShellFinal.Select

@[expose] public noncomputable section
namespace Corner.ShellFinal
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

open ShellFree

theorem from_splitting {S : Set (Field N)} (hv : Calibrated v) (hN : 2 ≤ N)
    (hs : SeedOK v N k I χ) (ha : 0 < a) (hn : Near (shell N) (marked N k I χ a) S)
    (h : Splitting v N k I χ) : ShellFamily v N S := by
  let d := tagged N k I χ a
  have hd : Geometry d := Means.mean_geometry (geometry hN) (marked_smooth hs)
  have hj : SphereJets v d k I χ := marked_jets hs
  obtain ⟨U,R,hu,hr,hr',H,h⟩ := h
  have hw : ZonalWitness v N k I χ U R H := ⟨hu,hr,hr',h⟩
  obtain ⟨V,hV⟩ := RefBuild.single_reference hv hd hj.2.1
  obtain ⟨m,_,_,hg,hi,hc,_⟩ := zonal_transfer hv hN U R H hw d hd hj V hV
  have he : d.surface = sphere N := surface
  have ht : IsConnected d.surface := he.symm ▸ unit_connected hN
  have hb : (1:ℝ)/10 ∈ Ioo 0 d.r₀ := by change _ ∈ Ioo (0:ℝ) (1/5); norm_num
  have hh := ShellSelect.responses hv hd hj.2.1 (unit_connected hN).nonempty hV hi hn hb
    ht.isPreconnected
  exact realize hN hs ha hb.2 hg (fun j => (hc j).2) hh

theorem prescribed {S : Set (Field N)} (hN : 3 ≤ N) (hS : Near (shell N) 0 S)
    (hs : ∀ (v : Normal), Calibrated v → ∀ k I χ, SeedOK v N k I χ → Splitting v N k I χ) :
    ∃ v : Normal, Calibrated v ∧ ShellFamily v N S := by
  obtain ⟨v,hv⟩ := normalProfiles
  have h₂ : 2 ≤ N := by omega
  obtain ⟨k,I,χ,a,hk,ha,hn⟩ := ShellSmall.data hv.1 h₂ hS
  exact ⟨v,hv.1,from_splitting hv.1 h₂ hk ha hn (hs v hv.1 k I χ hk)⟩

end Corner.ShellFinal
