module
public import FacetElim
@[expose] public section
namespace HLSmells
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def st0:Step:=⟨(0,9),⟨110228,98135⟩,⟨110230,98135⟩⟩
def st1:Step:=⟨(2,0),⟨349882,17640⟩,⟨349882,17643⟩⟩
def st2:Step:=⟨(2,4),⟨349882,17640⟩,⟨349882,18408⟩⟩
def st3:Step:=⟨(2,8),⟨349882,17640⟩,⟨349882,214248⟩⟩
def st4:Step:=⟨(2,9),⟨87690,227115⟩,⟨437215,34940⟩⟩
def st5:Step:=⟨(6,4),⟨358042,17512⟩,⟨358042,18280⟩⟩
def st6:Step:=⟨(6,6),⟨358042,17512⟩,⟨358042,29800⟩⟩
def st7:Step:=⟨(6,8),⟨358042,17512⟩,⟨358042,214120⟩⟩
def st8:Step:=⟨(6,9),⟨83610,227179⟩,⟨433135,35004⟩⟩
def st9:Step:=⟨(9,0),⟨108221,219124⟩,⟨416126,240632⟩⟩
def st10:Step:=⟨(9,1),⟨110228,98131⟩,⟨417128,180131⟩⟩
def st11:Step:=⟨(9,3),⟨87706,227115⟩,⟨87706,227307⟩⟩
def st12:Step:=⟨(9,4),⟨110231,97375⟩,⟨417131,179375⟩⟩
def st13:Step:=⟨(9,8),⟨110261,24535⟩,⟨417146,45035⟩⟩
def st14:Step:=⟨(0,0),⟨349880,214752⟩,⟨349880,214755⟩⟩
def st15:Step:=⟨(0,5),⟨109460,97111⟩,⟨109462,97111⟩⟩
def st16:Step:=⟨(0,6),⟨358040,214624⟩,⟨358040,226912⟩⟩
def st17:Step:=⟨(1,0),⟨104126,219131⟩,⟨104126,219128⟩⟩
def st18:Step:=⟨(1,4),⟨416126,240632⟩,⟨416126,239864⟩⟩
def st19:Step:=⟨(1,8),⟨416126,240632⟩,⟨416126,44024⟩⟩
def st20:Step:=⟨(2,3),⟨109445,219927⟩,⟨109493,219927⟩⟩
def st21:Step:=⟨(2,5),⟨109477,219927⟩,⟨109493,219927⟩⟩
def st22:Step:=⟨(2,6),⟨87738,227307⟩,⟨437215,34940⟩⟩
def st23:Step:=⟨(3,4),⟨350127,17596⟩,⟨350127,18108⟩⟩
def st24:Step:=⟨(4,0),⟨113558,97112⟩,⟨101270,97115⟩⟩
def st25:Step:=⟨(4,3),⟨109493,220119⟩,⟨109445,219927⟩⟩
def st26:Step:=⟨(4,4),⟨375702,18520⟩,⟨375702,19288⟩⟩
def st27:Step:=⟨(4,6),⟨375702,18520⟩,⟨375702,30808⟩⟩
def st28:Step:=⟨(4,8),⟨375702,18520⟩,⟨375702,215128⟩⟩
def st29:Step:=⟨(5,0),⟨417146,45035⟩,⟨417146,45032⟩⟩
def st30:Step:=⟨(5,3),⟨89754,98091⟩,⟨89754,98283⟩⟩
def st31:Step:=⟨(5,4),⟨417146,45035⟩,⟨417146,44267⟩⟩
def st32:Step:=⟨(5,6),⟨376470,19544⟩,⟨376470,31832⟩⟩
def st33:Step:=⟨(5,8),⟨110261,221143⟩,⟨417146,45035⟩⟩
def st34:Step:=⟨(6,0),⟨113558,97115⟩,⟨101270,97115⟩⟩
def st35:Step:=⟨(6,1),⟨110230,98139⟩,⟨102038,98139⟩⟩
def st36:Step:=⟨(6,2),⟨93851,97903⟩,⟨85659,97903⟩⟩
def st37:Step:=⟨(6,5),⟨371604,215888⟩,⟨375700,215888⟩⟩
def st38:Step:=⟨(7,0),⟨382650,17640⟩,⟨382650,17643⟩⟩
def st39:Step:=⟨(7,4),⟨120506,219115⟩,⟨120506,218347⟩⟩
def st40:Step:=⟨(7,8),⟨382650,17640⟩,⟨382650,214248⟩⟩
def st41:Step:=⟨(8,4),⟨105455,88510⟩,⟨122554,89323⟩⟩
def st42:Step:=⟨(8,6),⟨419679,33916⟩,⟨419679,42108⟩⟩
def st43:Step:=⟨(8,8),⟨419679,33916⟩,⟨419679,164988⟩⟩
def st44:Step:=⟨(9,2),⟨96169,227236⟩,⟨441174,244568⟩⟩
def st45:Step:=⟨(9,5),⟨113573,220052⟩,⟨423770,239464⟩⟩
def st46:Step:=⟨(9,6),⟨437215,34940⟩,⟨87738,215019⟩⟩
def st47:Step:=⟨(0,1),⟨415595,177327⟩,⟨109462,228191⟩⟩
def st48:Step:=⟨(0,4),⟨122554,89835⟩,⟨419807,173180⟩⟩
def st49:Step:=⟨(0,7),⟨120744,218795⟩,⟨120745,218795⟩⟩
def st50:Step:=⟨(0,8),⟨120747,218799⟩,⟨453463,43103⟩⟩
def st51:Step:=⟨(1,6),⟨436063,177276⟩,⟨436063,164988⟩⟩
def st52:Step:=⟨(2,1),⟨122507,89647⟩,⟨122555,89647⟩⟩
def st53:Step:=⟨(2,2),⟨122507,89647⟩,⟨122539,89647⟩⟩
def st54:Step:=⟨(2,7),⟨436191,164988⟩,⟨89754,98283⟩⟩
def st55:Step:=⟨(3,0),⟨436063,177276⟩,⟨89850,94187⟩⟩
def st56:Step:=⟨(3,2),⟨358040,227168⟩,⟨354204,214896⟩⟩
def st57:Step:=⟨(3,3),⟨417274,45032⟩,⟨125877,219671⟩⟩
def st58:Step:=⟨(3,5),⟨415592,243619⟩,⟨423912,165792⟩⟩
def st59:Step:=⟨(3,6),⟨113622,97114⟩,⟨449899,167087⟩⟩
def st60:Step:=⟨(3,8),⟨104190,219130⟩,⟨453463,43103⟩⟩
def st61:Step:=⟨(3,9),⟨113430,228186⟩,⟨449899,167087⟩⟩
def st62:Step:=⟨(4,1),⟨437076,244563⟩,⟨437079,47199⟩⟩
def st63:Step:=⟨(4,2),⟨358040,227168⟩,⟨358296,227168⟩⟩
def st64:Step:=⟨(4,5),⟨109493,219927⟩,⟨109237,220119⟩⟩
def st65:Step:=⟨(4,9),⟨109493,219927⟩,⟨108725,220119⟩⟩
def st66:Step:=⟨(5,1),⟨417128,180131⟩,⟨417131,179375⟩⟩
def st67:Step:=⟨(5,5),⟨456666,42088⟩,⟨109237,221143⟩⟩
def st68:Step:=⟨(5,9),⟨456666,42088⟩,⟨107189,218071⟩⟩
def st69:Step:=⟨(6,3),⟨450042,44264⟩,⟨109477,220055⟩⟩
def st70:Step:=⟨(6,7),⟨416254,44024⟩,⟨120745,218791⟩⟩
def st71:Step:=⟨(7,3),⟨108213,219095⟩,⟨124597,218839⟩⟩
def st72:Step:=⟨(7,5),⟨415592,243619⟩,⟨425448,167840⟩⟩
def st73:Step:=⟨(7,6),⟨436191,164988⟩,⟨89786,90091⟩⟩
def st74:Step:=⟨(7,9),⟨417131,179375⟩,⟨77463,97887⟩⟩
def st75:Step:=⟨(8,0),⟨431983,177340⟩,⟨169839,177598⟩⟩
def st76:Step:=⟨(8,5),⟨122795,86703⟩,⟨122795,87727⟩⟩
def st77:Step:=⟨(9,7),⟨436063,177276⟩,⟨351151,31420⟩⟩
def st78:Step:=⟨(0,2),⟨456666,42088⟩,⟨126644,89815⟩⟩
def st79:Step:=⟨(0,3),⟨122555,89839⟩,⟨122555,89647⟩⟩
def st80:Step:=⟨(1,1),⟨87977,227243⟩,⟨437207,34908⟩⟩
def st81:Step:=⟨(1,2),⟨116409,218855⟩,⟨108217,219127⟩⟩
def st82:Step:=⟨(1,3),⟨457686,43096⟩,⟨116409,218855⟩⟩
def st83:Step:=⟨(1,5),⟨456666,42088⟩,⟨125621,218839⟩⟩
def st84:Step:=⟨(1,7),⟨89515,81583⟩,⟨89451,179887⟩⟩
def st85:Step:=⟨(1,9),⟨116409,218855⟩,⟨124593,218823⟩⟩
def st86:Step:=⟨(3,1),⟨436063,177276⟩,⟨436191,164988⟩⟩
def st87:Step:=⟨(3,7),⟨437079,47199⟩,⟨87915,161455⟩⟩
def st88:Step:=⟨(4,7),⟨456666,42088⟩,⟨235375,193982⟩⟩
def st89:Step:=⟨(5,2),⟨121771,88751⟩,⟨122795,88751⟩⟩
def st90:Step:=⟨(5,7),⟨436063,177276⟩,⟨437087,47228⟩⟩
def st91:Step:=⟨(7,1),⟨450027,167084⟩,⟨417259,167084⟩⟩
def st92:Step:=⟨(7,7),⟨436063,177276⟩,⟨419679,177276⟩⟩
def st93:Step:=⟨(8,1),⟨457686,43096⟩,⟨420220,240624⟩⟩
def st94:Step:=⟨(8,3),⟨436063,177276⟩,⟨431983,177340⟩⟩
def st95:Step:=⟨(8,7),⟨420220,240624⟩,⟨89515,130735⟩⟩
def st96:Step:=⟨(8,9),⟨419807,173180⟩,⟨38895,136638⟩⟩
def st97:Step:=⟨(7,2),⟨419807,173180⟩,⟨104122,219115⟩⟩
def st98:Step:=⟨(8,2),⟨419807,173180⟩,⟨450027,167084⟩⟩
def S99:List Step:=[st0,st1,st2,st3,st4,st5,st6,st7,st8,st9,st10,st11,st12,st13,st14,st15,st16,st17,st18,st19,st20,st21,st22,st23,st24,st25,st26,st27,st28,st29,st30,st31,st32,st33,st34,st35,st36,st37,st38,st39,st40,st41,st42,st43,st44,st45,st46,st47,st48,st49,st50,st51,st52,st53,st54,st55,st56,st57,st58,st59,st60,st61,st62,st63,st64,st65,st66,st67,st68,st69,st70,st71,st72,st73,st74,st75,st76,st77,st78,st79,st80,st81,st82,st83,st84,st85,st86,st87,st88,st89,st90,st91,st92,st93,st94,st95,st96,st97,st98]
def K0:List Cell:=[(9,9)]
def K1:List Cell:=(0,9)::K0
theorem ok0:ok K0 st0:=by decide +kernel
def K2:List Cell:=(2,0)::K1
theorem ok1:ok K1 st1:=by decide +kernel
def K3:List Cell:=(2,4)::K2
theorem ok2:ok K2 st2:=by decide +kernel
def K4:List Cell:=(2,8)::K3
theorem ok3:ok K3 st3:=by decide +kernel
def K5:List Cell:=(2,9)::K4
theorem ok4:ok K4 st4:=by decide +kernel
def K6:List Cell:=(6,4)::K5
theorem ok5:ok K5 st5:=by decide +kernel
def K7:List Cell:=(6,6)::K6
theorem ok6:ok K6 st6:=by decide +kernel
def K8:List Cell:=(6,8)::K7
theorem ok7:ok K7 st7:=by decide +kernel
def K9:List Cell:=(6,9)::K8
theorem ok8:ok K8 st8:=by decide +kernel
def K10:List Cell:=(9,0)::K9
theorem ok9:ok K9 st9:=by decide +kernel
def K11:List Cell:=(9,1)::K10
theorem ok10:ok K10 st10:=by decide +kernel
def K12:List Cell:=(9,3)::K11
theorem ok11:ok K11 st11:=by decide +kernel
def K13:List Cell:=(9,4)::K12
theorem ok12:ok K12 st12:=by decide +kernel
def K14:List Cell:=(9,8)::K13
theorem ok13:ok K13 st13:=by decide +kernel
def K15:List Cell:=(0,0)::K14
theorem ok14:ok K14 st14:=by decide +kernel
def K16:List Cell:=(0,5)::K15
theorem ok15:ok K15 st15:=by decide +kernel
def K17:List Cell:=(0,6)::K16
theorem ok16:ok K16 st16:=by decide +kernel
def K18:List Cell:=(1,0)::K17
theorem ok17:ok K17 st17:=by decide +kernel
def K19:List Cell:=(1,4)::K18
theorem ok18:ok K18 st18:=by decide +kernel
def K20:List Cell:=(1,8)::K19
theorem ok19:ok K19 st19:=by decide +kernel
def K21:List Cell:=(2,3)::K20
theorem ok20:ok K20 st20:=by decide +kernel
def K22:List Cell:=(2,5)::K21
theorem ok21:ok K21 st21:=by decide +kernel
def K23:List Cell:=(2,6)::K22
theorem ok22:ok K22 st22:=by decide +kernel
def K24:List Cell:=(3,4)::K23
theorem ok23:ok K23 st23:=by decide +kernel
def K25:List Cell:=(4,0)::K24
theorem ok24:ok K24 st24:=by decide +kernel
def K26:List Cell:=(4,3)::K25
theorem ok25:ok K25 st25:=by decide +kernel
def K27:List Cell:=(4,4)::K26
theorem ok26:ok K26 st26:=by decide +kernel
def K28:List Cell:=(4,6)::K27
theorem ok27:ok K27 st27:=by decide +kernel
def K29:List Cell:=(4,8)::K28
theorem ok28:ok K28 st28:=by decide +kernel
def K30:List Cell:=(5,0)::K29
theorem ok29:ok K29 st29:=by decide +kernel
def K31:List Cell:=(5,3)::K30
theorem ok30:ok K30 st30:=by decide +kernel
def K32:List Cell:=(5,4)::K31
theorem ok31:ok K31 st31:=by decide +kernel
def K33:List Cell:=(5,6)::K32
theorem ok32:ok K32 st32:=by decide +kernel
def K34:List Cell:=(5,8)::K33
theorem ok33:ok K33 st33:=by decide +kernel
def K35:List Cell:=(6,0)::K34
theorem ok34:ok K34 st34:=by decide +kernel
def K36:List Cell:=(6,1)::K35
theorem ok35:ok K35 st35:=by decide +kernel
def K37:List Cell:=(6,2)::K36
theorem ok36:ok K36 st36:=by decide +kernel
def K38:List Cell:=(6,5)::K37
theorem ok37:ok K37 st37:=by decide +kernel
def K39:List Cell:=(7,0)::K38
theorem ok38:ok K38 st38:=by decide +kernel
def K40:List Cell:=(7,4)::K39
theorem ok39:ok K39 st39:=by decide +kernel
def K41:List Cell:=(7,8)::K40
theorem ok40:ok K40 st40:=by decide +kernel
def K42:List Cell:=(8,4)::K41
theorem ok41:ok K41 st41:=by decide +kernel
def K43:List Cell:=(8,6)::K42
theorem ok42:ok K42 st42:=by decide +kernel
def K44:List Cell:=(8,8)::K43
theorem ok43:ok K43 st43:=by decide +kernel
def K45:List Cell:=(9,2)::K44
theorem ok44:ok K44 st44:=by decide +kernel
def K46:List Cell:=(9,5)::K45
theorem ok45:ok K45 st45:=by decide +kernel
def K47:List Cell:=(9,6)::K46
theorem ok46:ok K46 st46:=by decide +kernel
def K48:List Cell:=(0,1)::K47
theorem ok47:ok K47 st47:=by decide +kernel
def K49:List Cell:=(0,4)::K48
theorem ok48:ok K48 st48:=by decide +kernel
def K50:List Cell:=(0,7)::K49
theorem ok49:ok K49 st49:=by decide +kernel
def K51:List Cell:=(0,8)::K50
theorem ok50:ok K50 st50:=by decide +kernel
def K52:List Cell:=(1,6)::K51
theorem ok51:ok K51 st51:=by decide +kernel
def K53:List Cell:=(2,1)::K52
theorem ok52:ok K52 st52:=by decide +kernel
def K54:List Cell:=(2,2)::K53
theorem ok53:ok K53 st53:=by decide +kernel
def K55:List Cell:=(2,7)::K54
theorem ok54:ok K54 st54:=by decide +kernel
def K56:List Cell:=(3,0)::K55
theorem ok55:ok K55 st55:=by decide +kernel
def K57:List Cell:=(3,2)::K56
theorem ok56:ok K56 st56:=by decide +kernel
def K58:List Cell:=(3,3)::K57
theorem ok57:ok K57 st57:=by decide +kernel
def K59:List Cell:=(3,5)::K58
theorem ok58:ok K58 st58:=by decide +kernel
def K60:List Cell:=(3,6)::K59
theorem ok59:ok K59 st59:=by decide +kernel
def K61:List Cell:=(3,8)::K60
theorem ok60:ok K60 st60:=by decide +kernel
def K62:List Cell:=(3,9)::K61
theorem ok61:ok K61 st61:=by decide +kernel
def K63:List Cell:=(4,1)::K62
theorem ok62:ok K62 st62:=by decide +kernel
def K64:List Cell:=(4,2)::K63
theorem ok63:ok K63 st63:=by decide +kernel
def K65:List Cell:=(4,5)::K64
theorem ok64:ok K64 st64:=by decide +kernel
def K66:List Cell:=(4,9)::K65
theorem ok65:ok K65 st65:=by decide +kernel
def K67:List Cell:=(5,1)::K66
theorem ok66:ok K66 st66:=by decide +kernel
def K68:List Cell:=(5,5)::K67
theorem ok67:ok K67 st67:=by decide +kernel
def K69:List Cell:=(5,9)::K68
theorem ok68:ok K68 st68:=by decide +kernel
def K70:List Cell:=(6,3)::K69
theorem ok69:ok K69 st69:=by decide +kernel
def K71:List Cell:=(6,7)::K70
theorem ok70:ok K70 st70:=by decide +kernel
def K72:List Cell:=(7,3)::K71
theorem ok71:ok K71 st71:=by decide +kernel
def K73:List Cell:=(7,5)::K72
theorem ok72:ok K72 st72:=by decide +kernel
def K74:List Cell:=(7,6)::K73
theorem ok73:ok K73 st73:=by decide +kernel
def K75:List Cell:=(7,9)::K74
theorem ok74:ok K74 st74:=by decide +kernel
def K76:List Cell:=(8,0)::K75
theorem ok75:ok K75 st75:=by decide +kernel
def K77:List Cell:=(8,5)::K76
theorem ok76:ok K76 st76:=by decide +kernel
def K78:List Cell:=(9,7)::K77
theorem ok77:ok K77 st77:=by decide +kernel
def K79:List Cell:=(0,2)::K78
theorem ok78:ok K78 st78:=by decide +kernel
def K80:List Cell:=(0,3)::K79
theorem ok79:ok K79 st79:=by decide +kernel
def K81:List Cell:=(1,1)::K80
theorem ok80:ok K80 st80:=by decide +kernel
def K82:List Cell:=(1,2)::K81
theorem ok81:ok K81 st81:=by decide +kernel
def K83:List Cell:=(1,3)::K82
theorem ok82:ok K82 st82:=by decide +kernel
def K84:List Cell:=(1,5)::K83
theorem ok83:ok K83 st83:=by decide +kernel
def K85:List Cell:=(1,7)::K84
theorem ok84:ok K84 st84:=by decide +kernel
def K86:List Cell:=(1,9)::K85
theorem ok85:ok K85 st85:=by decide +kernel
def K87:List Cell:=(3,1)::K86
theorem ok86:ok K86 st86:=by decide +kernel
def K88:List Cell:=(3,7)::K87
theorem ok87:ok K87 st87:=by decide +kernel
def K89:List Cell:=(4,7)::K88
theorem ok88:ok K88 st88:=by decide +kernel
def K90:List Cell:=(5,2)::K89
theorem ok89:ok K89 st89:=by decide +kernel
def K91:List Cell:=(5,7)::K90
theorem ok90:ok K90 st90:=by decide +kernel
def K92:List Cell:=(7,1)::K91
theorem ok91:ok K91 st91:=by decide +kernel
def K93:List Cell:=(7,7)::K92
theorem ok92:ok K92 st92:=by decide +kernel
def K94:List Cell:=(8,1)::K93
theorem ok93:ok K93 st93:=by decide +kernel
def K95:List Cell:=(8,3)::K94
theorem ok94:ok K94 st94:=by decide +kernel
def K96:List Cell:=(8,7)::K95
theorem ok95:ok K95 st95:=by decide +kernel
def K97:List Cell:=(8,9)::K96
theorem ok96:ok K96 st96:=by decide +kernel
def K98:List Cell:=(7,2)::K97
theorem ok97:ok K97 st97:=by decide +kernel
def K99:List Cell:=(8,2)::K98
theorem ok98:ok K98 st98:=by decide +kernel
theorem finalCover:∀e:Cell,e∈K99:=by decide +kernel
theorem all_checked:check K0 S99=true:=by
  unfold S99
  rw [check,decide_eq_true ok0,Bool.true_and]
  change check K1 _=true
  rw [check,decide_eq_true ok1,Bool.true_and]
  change check K2 _=true
  rw [check,decide_eq_true ok2,Bool.true_and]
  change check K3 _=true
  rw [check,decide_eq_true ok3,Bool.true_and]
  change check K4 _=true
  rw [check,decide_eq_true ok4,Bool.true_and]
  change check K5 _=true
  rw [check,decide_eq_true ok5,Bool.true_and]
  change check K6 _=true
  rw [check,decide_eq_true ok6,Bool.true_and]
  change check K7 _=true
  rw [check,decide_eq_true ok7,Bool.true_and]
  change check K8 _=true
  rw [check,decide_eq_true ok8,Bool.true_and]
  change check K9 _=true
  rw [check,decide_eq_true ok9,Bool.true_and]
  change check K10 _=true
  rw [check,decide_eq_true ok10,Bool.true_and]
  change check K11 _=true
  rw [check,decide_eq_true ok11,Bool.true_and]
  change check K12 _=true
  rw [check,decide_eq_true ok12,Bool.true_and]
  change check K13 _=true
  rw [check,decide_eq_true ok13,Bool.true_and]
  change check K14 _=true
  rw [check,decide_eq_true ok14,Bool.true_and]
  change check K15 _=true
  rw [check,decide_eq_true ok15,Bool.true_and]
  change check K16 _=true
  rw [check,decide_eq_true ok16,Bool.true_and]
  change check K17 _=true
  rw [check,decide_eq_true ok17,Bool.true_and]
  change check K18 _=true
  rw [check,decide_eq_true ok18,Bool.true_and]
  change check K19 _=true
  rw [check,decide_eq_true ok19,Bool.true_and]
  change check K20 _=true
  rw [check,decide_eq_true ok20,Bool.true_and]
  change check K21 _=true
  rw [check,decide_eq_true ok21,Bool.true_and]
  change check K22 _=true
  rw [check,decide_eq_true ok22,Bool.true_and]
  change check K23 _=true
  rw [check,decide_eq_true ok23,Bool.true_and]
  change check K24 _=true
  rw [check,decide_eq_true ok24,Bool.true_and]
  change check K25 _=true
  rw [check,decide_eq_true ok25,Bool.true_and]
  change check K26 _=true
  rw [check,decide_eq_true ok26,Bool.true_and]
  change check K27 _=true
  rw [check,decide_eq_true ok27,Bool.true_and]
  change check K28 _=true
  rw [check,decide_eq_true ok28,Bool.true_and]
  change check K29 _=true
  rw [check,decide_eq_true ok29,Bool.true_and]
  change check K30 _=true
  rw [check,decide_eq_true ok30,Bool.true_and]
  change check K31 _=true
  rw [check,decide_eq_true ok31,Bool.true_and]
  change check K32 _=true
  rw [check,decide_eq_true ok32,Bool.true_and]
  change check K33 _=true
  rw [check,decide_eq_true ok33,Bool.true_and]
  change check K34 _=true
  rw [check,decide_eq_true ok34,Bool.true_and]
  change check K35 _=true
  rw [check,decide_eq_true ok35,Bool.true_and]
  change check K36 _=true
  rw [check,decide_eq_true ok36,Bool.true_and]
  change check K37 _=true
  rw [check,decide_eq_true ok37,Bool.true_and]
  change check K38 _=true
  rw [check,decide_eq_true ok38,Bool.true_and]
  change check K39 _=true
  rw [check,decide_eq_true ok39,Bool.true_and]
  change check K40 _=true
  rw [check,decide_eq_true ok40,Bool.true_and]
  change check K41 _=true
  rw [check,decide_eq_true ok41,Bool.true_and]
  change check K42 _=true
  rw [check,decide_eq_true ok42,Bool.true_and]
  change check K43 _=true
  rw [check,decide_eq_true ok43,Bool.true_and]
  change check K44 _=true
  rw [check,decide_eq_true ok44,Bool.true_and]
  change check K45 _=true
  rw [check,decide_eq_true ok45,Bool.true_and]
  change check K46 _=true
  rw [check,decide_eq_true ok46,Bool.true_and]
  change check K47 _=true
  rw [check,decide_eq_true ok47,Bool.true_and]
  change check K48 _=true
  rw [check,decide_eq_true ok48,Bool.true_and]
  change check K49 _=true
  rw [check,decide_eq_true ok49,Bool.true_and]
  change check K50 _=true
  rw [check,decide_eq_true ok50,Bool.true_and]
  change check K51 _=true
  rw [check,decide_eq_true ok51,Bool.true_and]
  change check K52 _=true
  rw [check,decide_eq_true ok52,Bool.true_and]
  change check K53 _=true
  rw [check,decide_eq_true ok53,Bool.true_and]
  change check K54 _=true
  rw [check,decide_eq_true ok54,Bool.true_and]
  change check K55 _=true
  rw [check,decide_eq_true ok55,Bool.true_and]
  change check K56 _=true
  rw [check,decide_eq_true ok56,Bool.true_and]
  change check K57 _=true
  rw [check,decide_eq_true ok57,Bool.true_and]
  change check K58 _=true
  rw [check,decide_eq_true ok58,Bool.true_and]
  change check K59 _=true
  rw [check,decide_eq_true ok59,Bool.true_and]
  change check K60 _=true
  rw [check,decide_eq_true ok60,Bool.true_and]
  change check K61 _=true
  rw [check,decide_eq_true ok61,Bool.true_and]
  change check K62 _=true
  rw [check,decide_eq_true ok62,Bool.true_and]
  change check K63 _=true
  rw [check,decide_eq_true ok63,Bool.true_and]
  change check K64 _=true
  rw [check,decide_eq_true ok64,Bool.true_and]
  change check K65 _=true
  rw [check,decide_eq_true ok65,Bool.true_and]
  change check K66 _=true
  rw [check,decide_eq_true ok66,Bool.true_and]
  change check K67 _=true
  rw [check,decide_eq_true ok67,Bool.true_and]
  change check K68 _=true
  rw [check,decide_eq_true ok68,Bool.true_and]
  change check K69 _=true
  rw [check,decide_eq_true ok69,Bool.true_and]
  change check K70 _=true
  rw [check,decide_eq_true ok70,Bool.true_and]
  change check K71 _=true
  rw [check,decide_eq_true ok71,Bool.true_and]
  change check K72 _=true
  rw [check,decide_eq_true ok72,Bool.true_and]
  change check K73 _=true
  rw [check,decide_eq_true ok73,Bool.true_and]
  change check K74 _=true
  rw [check,decide_eq_true ok74,Bool.true_and]
  change check K75 _=true
  rw [check,decide_eq_true ok75,Bool.true_and]
  change check K76 _=true
  rw [check,decide_eq_true ok76,Bool.true_and]
  change check K77 _=true
  rw [check,decide_eq_true ok77,Bool.true_and]
  change check K78 _=true
  rw [check,decide_eq_true ok78,Bool.true_and]
  change check K79 _=true
  rw [check,decide_eq_true ok79,Bool.true_and]
  change check K80 _=true
  rw [check,decide_eq_true ok80,Bool.true_and]
  change check K81 _=true
  rw [check,decide_eq_true ok81,Bool.true_and]
  change check K82 _=true
  rw [check,decide_eq_true ok82,Bool.true_and]
  change check K83 _=true
  rw [check,decide_eq_true ok83,Bool.true_and]
  change check K84 _=true
  rw [check,decide_eq_true ok84,Bool.true_and]
  change check K85 _=true
  rw [check,decide_eq_true ok85,Bool.true_and]
  change check K86 _=true
  rw [check,decide_eq_true ok86,Bool.true_and]
  change check K87 _=true
  rw [check,decide_eq_true ok87,Bool.true_and]
  change check K88 _=true
  rw [check,decide_eq_true ok88,Bool.true_and]
  change check K89 _=true
  rw [check,decide_eq_true ok89,Bool.true_and]
  change check K90 _=true
  rw [check,decide_eq_true ok90,Bool.true_and]
  change check K91 _=true
  rw [check,decide_eq_true ok91,Bool.true_and]
  change check K92 _=true
  rw [check,decide_eq_true ok92,Bool.true_and]
  change check K93 _=true
  rw [check,decide_eq_true ok93,Bool.true_and]
  change check K94 _=true
  rw [check,decide_eq_true ok94,Bool.true_and]
  change check K95 _=true
  rw [check,decide_eq_true ok95,Bool.true_and]
  change check K96 _=true
  rw [check,decide_eq_true ok96,Bool.true_and]
  change check K97 _=true
  rw [check,decide_eq_true ok97,Bool.true_and]
  change check K98 _=true
  rw [check,decide_eq_true ok98,Bool.true_and]
  change check K99 _=true
  exact decide_eq_true finalCover
def witness:Word:=⟨110228,98135⟩
theorem witness_tight:isTight witness:=by decide +kernel
#print axioms all_checked
end HLSmells
